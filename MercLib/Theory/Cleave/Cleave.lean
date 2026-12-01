module

public import Mathlib.Data.Multiset.Basic
public import Cslib.Foundations.Semantics.LTS.Bisimulation

@[expose] public section

/-!
# Decomposing linear processes (cleave)

The decomposition of a monolithic linear process equation into two components of
[M. Laveaux and T. A. C. Willemse, *Decomposing Monolithic Processes in a Process Algebra with
Multi-actions*][Laveaux2021b] (the theory behind mCRL2's `lpscleave`): Definitions 2.4–2.11, 4.2,
4.4, 4.6, 5.1 and 5.2, and Theorems 4.8 and 5.3.

The paper works with syntactic expressions and substitutions. Here, as in
`MercLib.ControlFlow.Lpe`, every expression of a summand is its semantics: a function of the
values of the process parameters `d` and of the sum variable `e`. A substitution `σ` is then a pair
`(d, e)`, and `[[σ(x)]]` is `x d e`. The free-variable requirements of Definitions 2.4 and 4.2 hold
by construction, except the one for the independent summands of a separation tuple, which is a
field of `SeparationTuple`. The parameters are indexed by `N`, the summands by `I`; parameter `j`
takes values in `D j` and the sum variable of summand `i` in `E i`.

A multi-action is a multiset of atoms (`Atom`): the actions `Act` of the monolithic process, and the
fresh labels `tag`, `sync^V_i`, `sync^W_i` and `sync_i` that the decomposition introduces, so these
are fresh by construction. Action labels are given by `lab : Act → Λ`, so that the allow operator
of the composition, which allows multisets of *labels* (Definition 2.11), can be stated as in the
paper.

**An assumption the paper leaves implicit.** Theorem 4.8 needs every parameter of `P` to belong to
`V` or `W` (`V ∪ W = univ`): the proof in the technical report rebuilds the state of `P` from the
states of the two components. Without it the theorem fails (`CleaveWithoutCoverUnsound`).

There is no page on the merc website for this theory yet.

## Main definitions

- `Lpe`, `Lpe.lts`: a linear process equation and its semantics (Definitions 2.4 and 2.5).
- `par`, `comm`, `allow`, `hide`: the operators `‖`, `Γ_C`, `∇_A` and `τ_H` on transition systems
  whose labels are multi-actions (Definitions 2.10 and 2.11).
- `gamma`: the communication function `γ_C` of Definition 2.9 for
  `C = {sync^V_i | sync^W_i → sync_i | i ∈ I}`.
- `SeparationTuple`, `SeparationTuple.lts`: a separation tuple and the component it induces
  (Definition 4.2).
- `composition`: the composition expression of the two components (Definition 4.4).
- `IsCleave`: two separation tuples are a cleave (Definition 4.6).
- `IsInvariant`, `SeparationTuple.restrict`: state invariants and restricted components
  (Definitions 5.1 and 5.2).

## Main statements

- `CleaveValid`: a cleave is a valid decomposition (Theorem 4.8).
- `InvariantCleaveValid`: so is a cleave whose components are restricted by a state invariant
  (Theorem 5.3).
- `CleaveWithoutCoverUnsound`: Theorem 4.8 does not hold when a parameter is in neither component.

## References

- [Laveaux2021b]
-/

namespace MercLib.Cleave

open Cslib

/-! ## Linear process equations -/

/-- A linear process equation (Definition 2.4) with parameters `N`, where parameter `j` has sort
`D j`, and summands `I`, where summand `i` has the sum variable of sort `E i`: summand `i` is enabled
in state `d` for the sum variable `e` if `cond i d e`, and then performs the multi-action
`act i d e` and leads to the state `next i d e`. -/
structure Lpe (N I : Type) (D : N → Type) (E : I → Type) (Act : Type) where
  /-- The enabling condition `c_i`. -/
  cond : (i : I) → ((j : N) → D j) → E i → Prop
  /-- The multi-action `α_i`. -/
  act : (i : I) → ((j : N) → D j) → E i → Multiset Act
  /-- The update expression `g_i`. -/
  next : (i : I) → ((j : N) → D j) → E i → ((j : N) → D j)

variable {N I : Type} {D : N → Type} {E : I → Type} {Act : Type}

/-- The semantics of a linear process equation (Definition 2.5): its states are the values of the
parameters. -/
def Lpe.lts (P : Lpe N I D E Act) : LTS ((j : N) → D j) (Multiset Act) where
  Tr d ω d' := ∃ i e, P.cond i d e ∧ ω = P.act i d e ∧ d' = P.next i d e

/-- The projection `d|U` of the parameter values `d` on the parameters `U`. -/
def proj (U : Set N) (d : (j : N) → D j) : (j : U) → D j := fun j => d j

/-- The transition system `lts` with every label `μ` replaced by `f μ`. -/
def relabel {S L L' : Type} (lts : LTS S L) (f : L → L') : LTS S L' where
  Tr s μ s' := ∃ μ₀, lts.Tr s μ₀ s' ∧ f μ₀ = μ

/-! ## Operators on multi-action transition systems -/

section Operators

variable {S S₁ S₂ α : Type}

/-- Parallel composition `L₁ ‖ L₂` (rules PAR, PAR_L and PAR_R of Definition 2.11). -/
def par (L₁ : LTS S₁ (Multiset α)) (L₂ : LTS S₂ (Multiset α)) :
    LTS (S₁ × S₂) (Multiset α) where
  Tr s ω s' :=
    (L₁.Tr s.1 ω s'.1 ∧ s'.2 = s.2) ∨ (L₂.Tr s.2 ω s'.2 ∧ s'.1 = s.1) ∨
      ∃ ω₁ ω₂, L₁.Tr s.1 ω₁ s'.1 ∧ L₂.Tr s.2 ω₂ s'.2 ∧ ω = ω₁ + ω₂

/-- Communication `Γ_C(L)` for the communication function `γ = γ_C` (rule COM). -/
def comm (γ : Multiset α → Multiset α) (L : LTS S (Multiset α)) : LTS S (Multiset α) where
  Tr s ω s' := ∃ ω₀, L.Tr s ω₀ s' ∧ ω = γ ω₀

/-- Allowing `∇_A(L)`: only the multi-actions in `A` remain (rule ALLOW). -/
def allow (A : Multiset α → Prop) (L : LTS S (Multiset α)) : LTS S (Multiset α) where
  Tr s ω s' := L.Tr s ω s' ∧ A ω

/-- Hiding `τ_H(L)`: the atoms for which `h` holds are removed from every multi-action (rule HIDE
with `θ_H` of Definition 2.10). -/
def hide (h : α → Bool) (L : LTS S (Multiset α)) : LTS S (Multiset α) where
  Tr s ω s' := ∃ ω₀, L.Tr s ω₀ s' ∧ ω = ω₀.filter (fun a => h a = false)

end Operators

/-! ## The labels of the decomposition -/

/-- The two components of a cleave, `V` (`left`) and `W` (`right`). -/
inductive Side
  | left
  | right
  deriving DecidableEq

/-- An atom of a multi-action of the composition: an action of the monolithic process, or one of
the fresh labels `tag`, `sync^V_i(h)`, `sync^W_i(h)` (`syncOf left i h`, `syncOf right i h`) and
`sync_i(h)` with synchronisation data `h : H`. -/
inductive Atom (Act I H : Type)
  | act (a : Act)
  | tag
  | syncOf (s : Side) (i : I) (h : H)
  | sync (i : I) (h : H)

/-- An action label: the label of an action of the monolithic process, or a fresh label. -/
inductive Label (Λ I : Type)
  | act (l : Λ)
  | tag
  | syncOf (s : Side) (i : I)
  | sync (i : I)

variable {H Λ : Type}

/-- The label of an atom, where `lab` gives the labels of the actions. -/
def Atom.label (lab : Act → Λ) : Atom Act I H → Label Λ I
  | .act a => .act (lab a)
  | .tag => .tag
  | .syncOf s i _ => .syncOf s i
  | .sync i _ => .sync i

/-- The atom is `tag`. -/
def Atom.isTag : Atom Act I H → Bool
  | .tag => true
  | _ => false

/-- The atom is some `sync_i(h)`. -/
def Atom.isSync : Atom Act I H → Bool
  | .sync _ _ => true
  | _ => false

/-- The summand and data of a `sync^s_i(h)` atom of side `s`. -/
def Atom.syncData (s : Side) : Atom Act I H → Option (I × H)
  | .syncOf s' i h => if s' = s then some (i, h) else none
  | _ => none

open scoped Classical in
/-- The communication function `γ_C` (Definition 2.9) for the communications
`C = {sync^V_i | sync^W_i → sync_i | i ∈ I}` of the composition. Applying the communications of
Definition 2.9 until none applies replaces every matching pair of `sync^V_i(h)` and `sync^W_i(h)`
by `sync_i(h)`; the number of these pairs for `(i, h)` is the minimum of the multiplicities of the
two atoms, which is the multiset intersection `m`. -/
noncomputable def gamma (ω : Multiset (Atom Act I H)) : Multiset (Atom Act I H) :=
  let m := ω.filterMap (Atom.syncData .left) ∩ ω.filterMap (Atom.syncData .right)
  ω - m.map (fun p => .syncOf .left p.1 p.2) - m.map (fun p => .syncOf .right p.1 p.2) +
    m.map (fun p => .sync p.1 p.2)

/-! ## Separation tuples and the composition -/

/-- A separation tuple `(U, K, J, c^U, α^U, h^U)` for `P` (Definition 4.2), with synchronisation
data in `H`: `U` are the parameters of the component, `J` its summands and `K ⊆ J` the independent
ones among them. For a dependent summand `i ∈ J \ K` the component uses the condition `cond i`, the
multi-action `act i` and the synchronisation data `sync i`. An independent summand uses the
condition, the multi-action and the update of `P` restricted to `U`, which must therefore only
depend on the parameters in `U` (the free-variable requirement of Definition 4.2). -/
structure SeparationTuple (P : Lpe N I D E Act) (H : Type) where
  /-- The parameters `U` of the component. -/
  U : Set N
  /-- The independent summands `K`. -/
  K : Set I
  /-- The summands `J` of the component. -/
  J : Set I
  /-- The conditions `c^U`. -/
  cond : (i : I) → ((j : N) → D j) → E i → Prop
  /-- The multi-actions `α^U`. -/
  act : (i : I) → ((j : N) → D j) → E i → Multiset Act
  /-- The synchronisation data `h^U`. -/
  sync : (i : I) → ((j : N) → D j) → E i → H
  /-- `K ⊆ J`. -/
  K_subset_J : K ⊆ J
  /-- The condition, multi-action and update restricted to `U` of an independent summand only
  depend on the parameters in `U`. -/
  independent : ∀ i ∈ K, ∀ (d d' : (j : N) → D j) (e : E i), (∀ j ∈ U, d j = d' j) →
    (P.cond i d e ↔ P.cond i d' e) ∧ P.act i d e = P.act i d' e ∧
      ∀ j ∈ U, P.next i d e j = P.next i d' e j

/-- The component `P_U` induced by a separation tuple (Definition 4.2), on side `s` (which decides
between `sync^V` and `sync^W`). Its states are the values of the parameters in `U`. A dependent
summand also sums over the values of the other parameters, so it ranges over all states `d` of `P`
with `d|U` the current state. -/
def SeparationTuple.lts {P : Lpe N I D E Act} (t : SeparationTuple P H) (s : Side) :
    LTS ((j : t.U) → D j) (Multiset (Atom Act I H)) where
  Tr u ω u' := ∃ i, ∃ e : E i, ∃ d : (j : N) → D j, proj t.U d = u ∧
    u' = proj t.U (P.next i d e) ∧
    ((i ∈ t.J ∧ i ∉ t.K ∧ t.cond i d e ∧
        ω = (t.act i d e).map .act + {Atom.syncOf s i (t.sync i d e)}) ∨
      (i ∈ t.K ∧ P.cond i d e ∧ ω = (P.act i d e).map .act + {Atom.tag}))

/-- The allowed multi-actions of the composition: those whose labels are the labels of a
multi-action `α_i` of `P`, or, for `i ∈ K`, of `α_i | tag`. -/
def allowed (P : Lpe N I D E Act) (lab : Act → Λ) (K : Set I) (ω : Multiset (Atom Act I H)) :
    Prop :=
  ∃ i, ∃ (d : (j : N) → D j) (e : E i),
    ω.map (Atom.label lab) = (P.act i d e).map (fun a => .act (lab a)) ∨
      (i ∈ K ∧ ω.map (Atom.label lab) = (P.act i d e).map (fun a => .act (lab a)) + {Label.tag})

/-- The composition expression of Definition 4.4,
`τ_{tag}(∇_A(τ_{sync}(Γ_C(P_V ‖ P_W))))` with `A` the allowed multi-actions for
`K = K_V ∪ K_W`. -/
noncomputable def composition (P : Lpe N I D E Act) (lab : Act → Λ) (tV tW : SeparationTuple P H) :
    LTS (((j : tV.U) → D j) × ((j : tW.U) → D j)) (Multiset (Atom Act I H)) :=
  hide Atom.isTag (allow (allowed P lab (tV.K ∪ tW.K))
    (hide Atom.isSync (comm gamma (par (tV.lts .left) (tW.lts .right)))))

/-- Two separation tuples `tV` and `tW` are a cleave of `P` (Definition 4.6). Requirement IND is
only required when the condition of the summand holds, which is weaker than the syntactic equality
`g_r|W = d|W` of the paper. -/
structure IsCleave (P : Lpe N I D E Act) (tV tW : SeparationTuple P H) : Prop where
  /-- SYN: `J_V = I \ K_W` and `J_W = I \ K_V`. -/
  syn : tV.J = tW.Kᶜ ∧ tW.J = tV.Kᶜ
  /-- IND: an independent summand of one component does not change the parameters of the other. -/
  ind : (∀ r ∈ tV.K, ∀ d (e : E r), P.cond r d e → ∀ j ∈ tW.U, P.next r d e j = d j) ∧
    (∀ r ∈ tW.K, ∀ d (e : E r), P.cond r d e → ∀ j ∈ tV.U, P.next r d e j = d j)
  /-- ORI: when summand `r` of `P` is enabled, so are those of both components, with the same
  synchronisation data and multi-actions that together are the one of `P`. -/
  ori : ∀ r ∈ tV.J ∩ tW.J, ∀ d (e : E r), P.cond r d e →
    tV.cond r d e ∧ tW.cond r d e ∧ tV.sync r d e = tW.sync r d e ∧
      tV.act r d e + tW.act r d e = P.act r d e
  /-- COM: when summand `r` of both components is enabled with the same synchronisation data, for
  the substitutions `(d, e)` and `(d', e')`, then summand `r` of `P` is enabled for a substitution
  `(dρ, eρ)` that agrees with `d` on `V` and with `d'` on `W`, with the same multi-action and
  updates. -/
  com : ∀ r ∈ tV.J ∩ tW.J, ∀ d (e : E r) d' (e' : E r), tV.cond r d e → tW.cond r d' e' →
    tV.sync r d e = tW.sync r d' e' →
    ∃ (dρ : (j : N) → D j) (eρ : E r), (∀ j ∈ tV.U, dρ j = d j) ∧ (∀ j ∈ tW.U, dρ j = d' j) ∧
      P.cond r dρ eρ ∧ tV.act r d e + tW.act r d' e' = P.act r dρ eρ ∧
      (∀ j ∈ tV.U, P.next r d e j = P.next r dρ eρ j) ∧
      (∀ j ∈ tW.U, P.next r d' e' j = P.next r dρ eρ j)

/-- **Theorem 4.8 of [Laveaux2021b].** If every parameter of `P` is in `V` or in `W`, and `tV` and
`tW` are a cleave of `P`, then every state `ι` of `P` is bisimilar to the state `(ι|V, ι|W)` of the
composition, a valid decomposition (Definition 3.1). -/
def CleaveValid (P : Lpe N I D E Act) (lab : Act → Λ) (tV tW : SeparationTuple P H) : Prop :=
  tV.U ∪ tW.U = Set.univ → IsCleave P tV tW →
    ∀ ι, LTS.Bisimilarity (relabel P.lts (Multiset.map .act)) (composition P lab tV tW) ι
      (proj tV.U ι, proj tW.U ι)

/-! ## State invariants -/

/-- `ψ` is a state invariant of `P` (Definition 5.1). -/
def IsInvariant (P : Lpe N I D E Act) (ψ : ((j : N) → D j) → Prop) : Prop :=
  ∀ i d (e : E i), P.cond i d e → ψ d → ψ (P.next i d e)

/-- The separation tuple `t` with the conditions of the summands in `C` strengthened by `ψ`
(Definition 5.2 applied to the induced component). -/
def SeparationTuple.restrict {P : Lpe N I D E Act} (t : SeparationTuple P H)
    (ψ : ((j : N) → D j) → Prop) (C : Set I) : SeparationTuple P H :=
  { t with cond := fun i d e => t.cond i d e ∧ (i ∈ C → ψ d) }

/-- **Theorem 5.3 of [Laveaux2021b].** If every parameter of `P` is in `V` or in `W`, `tV` and `tW`
are a cleave of `P` and `ψ` is a state invariant of `P`, then every state `ι` of `P` in which `ψ`
holds is bisimilar to the state `(ι|V, ι|W)` of the composition of the components in which the
conditions of the summands in `J_V ∩ J_W` are strengthened by `ψ`. -/
def InvariantCleaveValid (P : Lpe N I D E Act) (lab : Act → Λ) (tV tW : SeparationTuple P H)
    (ψ : ((j : N) → D j) → Prop) : Prop :=
  tV.U ∪ tW.U = Set.univ → IsCleave P tV tW → IsInvariant P ψ →
    ∀ ι, ψ ι → LTS.Bisimilarity (relabel P.lts (Multiset.map .act))
      (composition P lab (tV.restrict ψ (tV.J ∩ tW.J)) (tW.restrict ψ (tV.J ∩ tW.J))) ι
      (proj tV.U ι, proj tW.U ι)

/-! ## The parameters must be covered -/

/-- **A cleave that leaves out a parameter need not be valid.** There is a linear process with a
single Boolean parameter and a cleave of it in which neither component has that parameter, such
that a state of the process is not bisimilar to the corresponding state of the composition. -/
def CleaveWithoutCoverUnsound : Prop :=
  ∃ (P : Lpe Unit Unit (fun _ => Bool) (fun _ => Unit) Unit) (tV tW : SeparationTuple P Unit)
    (ι : Unit → Bool), IsCleave P tV tW ∧
    ¬ LTS.Bisimilarity (relabel P.lts (Multiset.map .act)) (composition P id tV tW) ι
      (proj tV.U ι, proj tW.U ι)

end MercLib.Cleave
