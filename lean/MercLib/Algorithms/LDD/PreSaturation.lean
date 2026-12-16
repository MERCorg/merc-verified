module

public import MercLib.Algorithms.LDD.Reachability

@[expose] public section

/-!
# Constrained backward saturation on list decision diagrams

Constrained predecessor saturation computes the least fixed point `μY. X ∪ (C ∩ pre(Y))`, the
vectors of `X` together with those of the constraint `C` that can reach `X` along a path of events
staying inside `C`, as introduced in [Y. Zhao and G. Ciardo, *Symbolic CTL Model Checking of
Asynchronous Systems Using Constrained Saturation*][Zhao2009] (ATVA 2009) and implemented in
oxidd's `saturate_predecessors` (`oxidd-rules-ldd/src/saturate.rs`) and Sylvan's
`sylvan_sys_lddmc_saturate_predecessors`.

**Modelling choices**
* Positions `p` are relative to the vectors from `p` on, as in `Ldd.saturate`. The Rust code passes
  absolute level numbers (`union_at`, `relational_predecessors_at`); that mapping is not modelled.
* The operation cache on `(node, constraint, epoch)` and parallel recursion are left out: a cached
  result equals the result of the call it caches.
* An event with `access = []` fires the identity relation and therefore adds no new predecessors;
  the Rust caller drops such events up front.
* Unlike forward reachability (`Reachability.lean`), no separate finiteness hypothesis is needed:
  `PreSat E p C X ⊆ X ∪ C`, and both `X` and `C` are well-formed LDDs and thus denote finite sets.

## Main definitions

- `ReachPre`, `PreSat`: the constrained backward reachable set `μY. X ∪ (C ∩ pre(Y))` for events
  with `top ≥ p`.
- `Ldd.firePre`, `Ldd.firePreTop`, `Ldd.zipSpineLeft`, `Ldd.saturatePre`.

## Main statements

- `SaturatePreCorrect`: `saturatePre E n p C X` is well-formed of height `n - p` and represents
  `PreSat E p C.denote X.denote`.
- `SaturatePreTerminates`: every round of the loop at `p < n` that does not stop grows `S` strictly
  inside the finite set `PreSat E p C.denote X.denote`.

## References

- [Y. Zhao and G. Ciardo, *Symbolic CTL Model Checking of Asynchronous Systems Using Constrained
  Saturation*][Zhao2009]
-/

namespace MercLib.LDD

variable {α : Type*}

/-- `ReachPre E p C X x`: from `x`, zero or more steps by events of `E` with `top ≥ p`, staying
    inside `C` before reaching `X`, reach a vector in `X`. -/
inductive ReachPre (E : List (Event α)) (p : ℕ) (C X : Set (List α)) : List α → Prop
  | base {x : List α} : x ∈ X → ReachPre E p C X x
  | step {x y : List α} (e : Event α) : e ∈ E → p ≤ e.top → x ∈ C → e.Fires p x y →
      ReachPre E p C X y → ReachPre E p C X x

/-- The constrained backward reachable set `μY. X ∪ (C ∩ pre(Y))` for the events of `E` whose `top`
    is at least `p`: the vectors of `X` and those of `C` that reach `X` through `C` only. -/
def PreSat (E : List (Event α)) (p : ℕ) (C X : Set (List α)) : Set (List α) :=
  {x | ReachPre E p C X x}

namespace Ldd

variable [LinearOrder α]

/-- `X` together with its predecessors in `C` under `e`, for `X` and `C` at position `p`. -/
def firePre (p : ℕ) (C X : Ldd α) (e : Event α) : Ldd α :=
  union X (predecessors (e.metaAt p) X e.rel C)

/-- Fires the events whose `top` is `p` backward on `X` within `C`, one after the other. -/
def firePreTop (E : List (Event α)) (p : ℕ) (C X : Ldd α) : Ldd α := Id.run do
  let mut S := X
  for e in E.filter (fun e => e.top == p) do
    S := firePre p C S e
  return S

/-- Walks the spine of `X` alongside the spine of `C`: for every value `v` of `X`, replaces its down
    child `d` by `f d e`, where `e` is the down child of `v` in `C` (or `zero` if `v` is absent from
    `C`). Values of `X` absent from `C` are kept with `f d zero`. -/
def zipSpineLeft (f : Ldd α → Ldd α → Ldd α) : Ldd α → Ldd α → Ldd α
  | node v d r, zero => mk v (f d zero) (zipSpineLeft f r zero)
  | node v d r, one => mk v (f d zero) (zipSpineLeft f r one)
  | node v d r, node w e s =>
    if v < w then mk v (f d zero) (zipSpineLeft f r (node w e s))
    else if w < v then zipSpineLeft f (node v d r) s
    else mk v (f d e) (zipSpineLeft f r s)
  | _, _ => zero
termination_by a b => sizeOf a + sizeOf b

/-- Constrained backward saturation of `X` within `C` at position `p`, for vectors of length `n`
    ([Y. Zhao and G. Ciardo, *Symbolic CTL Model Checking of Asynchronous Systems Using Constrained
    Saturation*][Zhao2009]): saturate every child of `X` against the matching child of `C`; then,
    until firing the events at `p` backward within `C` adds nothing, fire them and saturate the
    children again. -/
def saturatePre (E : List (Event α)) (n p : ℕ) (C X : Ldd α) : Ldd α :=
  if _h : p < n then
    match X, C with
    | zero, _ => zero
    | _, zero => X
    | _, _ =>
      let below := fun S => zipSpineLeft (fun d e => saturatePre E n (p + 1) e d) S C
      fixLoop (firePreTop E p C) below (below X)
  else X
termination_by n - p

end Ldd

open Ldd

variable [LinearOrder α]

/-- Contract: for vectors of length `n`, events well-formed for them, `p ≤ n`, and well-formed `X`
    and `C` of height `n - p`, constrained backward saturation `saturatePre E n p C X` returns a
    well-formed LDD of height `n - p` representing `PreSat E p C.denote X.denote`. With `p = 0`
    this is `μY. X ∪ (C ∩ pre(Y))`. -/
def SaturatePreCorrect (E : List (Event α)) (n p : ℕ) (C X : Ldd α) : Prop :=
  (∀ e ∈ E, e.WellFormed n) → p ≤ n → X.WellFormed (n - p) → C.WellFormed (n - p) →
    (saturatePre E n p C X).WellFormed (n - p) ∧
      (saturatePre E n p C X).denote = PreSat E p C.denote X.denote

/-- Contract (termination): in the loop of `saturatePre E n p C X` at `p < n`, a round from a
    well-formed `S` of height `n - p` between `X` and `PreSat E p C X`, in which firing the events
    at `p` changes `S`, ends in a strictly larger subset of `PreSat E p C X`. Since
    `PreSat E p C X ⊆ X ∪ C` is finite, the loop stops. -/
def SaturatePreTerminates (E : List (Event α)) (n p : ℕ) (C X : Ldd α) : Prop :=
  (∀ e ∈ E, e.WellFormed n) → p < n → X.WellFormed (n - p) → C.WellFormed (n - p) →
    ∀ S : Ldd α, S.WellFormed (n - p) → X.denote ⊆ S.denote →
      S.denote ⊆ PreSat E p C.denote X.denote → firePreTop E p C S ≠ S →
        let S' := zipSpineLeft (fun d e => saturatePre E n (p + 1) e d) (firePreTop E p C S) C
        S.denote ⊂ S'.denote ∧ S'.denote ⊆ PreSat E p C.denote X.denote

end MercLib.LDD
