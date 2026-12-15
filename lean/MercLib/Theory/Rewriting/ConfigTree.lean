module

public import MercLib.Theory.Rewriting.SetAutomatonPartition
public import Cslib.Foundations.Relation.Defs

@[expose] public section

/-!
# Rewriting with configuration trees

The setting of Sections 2, 3.1, 5 and 6 of [M. Bouwman and R. Erkens, *Term Rewriting Based on Set
Automaton Matching*][Bouwman2023]: rewrite rules over a ranked alphabet, the rewrite relation on
ground terms, and the configuration trees that record how far a set automaton has matched a term.
The rewrite procedures themselves are in `MercLib.Algorithms.Rewriting.Sabre`.

Ground terms are the closed terms `Pat F` of `MercLib.Theory.Rewriting.SetAutomaton`. The sides of
a rule are terms `Tm F V` with named variables; `Tm.toPat` forgets the names, giving the pattern
the set automaton matches. The automaton is the one of `MercLib.Theory.Rewriting.SetAutomatonPartition`
for an arbitrary admissible partition relation `P`, so that it covers both the dependency relation
of the paper (Section 4) and the outermost-preserving relation of SABRE (Section 7).

**Conditional rules.** The paper does not treat conditions ("the implementation is ahead of the
theory in this regard", Section 7). Here a rule may carry a condition `cond`, a Boolean test on the
instance of its left-hand side, and the rule applies only where the test holds. A condition is an
oracle: which conditions merc evaluates, and how, is not fixed here.

## Main definitions

- `Tm`: terms with variables; `Tm.subst`, `Tm.toPat`, `Tm.vars`, `Tm.varPos`, `Tm.Linear`.
- `Rule`, `Rule.WF`, `Rule.holds`: rewrite rules, possibly conditional.
- `replace`: `t[u]_p`.
- `RewritesAt`, `Step`: `t →(ℓ→r)@p t'` and the rewrite relation on ground terms.
- `PreMatches`, `Consistent`: pre-matching and consistency with `π(ℓ)` (Section 6).
- `RuleAt`: a rule at a position, a redex or a pre-match.
- `Rule.guarded`, `sideCheck`, `sensitive`: the rules whose matches need a check, the check, and
  the variable positions it depends on.
- `CT`: configuration trees, with `CT.nodes`, `CT.buds`, `CT.grow`, `CT.prune` and
  `CT.subNodes` (the nodes of `ct[p]`).
- `FragmentAt`, `IsFragment`: `ct ⊑ completed(t)` (Section 5.1).
- `ruleMatches`: `matches(s, p, t)`, with rules in place of patterns (`η'`, Section 4.5).

## References

* [M. Bouwman and R. Erkens, *Term Rewriting Based on Set Automaton Matching*][Bouwman2023]
* [R. Erkens and J. F. Groote, *A Set Automaton to Locate All Pattern Matches in a Term*][Erkens2021]
-/

namespace MercLib.Sabre

open SetAutomaton

/-! ## Terms with variables -/

/-- Terms over the function symbols `F` with variables `V`. -/
inductive Tm (F V : Type) where
  | var (x : V) : Tm F V
  | app (f : F) (args : List (Tm F V)) : Tm F V

variable {F V : Type}

namespace Tm

mutual

/-- `tσ`: replace every variable `x` by the ground term `σ x`. -/
def subst (σ : V → Pat F) : Tm F V → Pat F
  | .var x => σ x
  | .app f args => .app f (substArgs σ args)

/-- `subst` on an argument list. -/
def substArgs (σ : V → Pat F) : List (Tm F V) → List (Pat F)
  | [] => []
  | t :: ts => subst σ t :: substArgs σ ts

end

mutual

/-- The pattern of a term: every variable becomes `ω`. -/
def toPat : Tm F V → Pat F
  | .var _ => .omega
  | .app f args => .app f (toPatArgs args)

/-- `toPat` on an argument list. -/
def toPatArgs : List (Tm F V) → List (Pat F)
  | [] => []
  | t :: ts => toPat t :: toPatArgs ts

end

mutual

/-- The variables of a term, in order and with multiplicity. -/
def vars : Tm F V → List V
  | .var x => [x]
  | .app _ args => varsArgs args

/-- `vars` on an argument list. -/
def varsArgs : List (Tm F V) → List V
  | [] => []
  | t :: ts => vars t ++ varsArgs ts

end

mutual

/-- The positions of the variables of a term, `E(t)`, each with its variable. -/
def varPos : Tm F V → List (V × Position)
  | .var x => [(x, [])]
  | .app _ args => varPosArgs args 1

/-- `varPos` on an argument list, the first argument having number `i`. -/
def varPosArgs : List (Tm F V) → ℕ → List (V × Position)
  | [], _ => []
  | t :: ts, i => (varPos t).map (fun a => (a.1, i :: a.2)) ++ varPosArgs ts (i + 1)

end

mutual

/-- The term respects the arities `ar`. -/
def WF (ar : F → ℕ) : Tm F V → Prop
  | .var _ => True
  | .app f args => args.length = ar f ∧ WFArgs ar args

/-- `WF` on an argument list. -/
def WFArgs (ar : F → ℕ) : List (Tm F V) → Prop
  | [] => True
  | t :: ts => WF ar t ∧ WFArgs ar ts

end

/-- No variable occurs twice. -/
def Linear (t : Tm F V) : Prop := t.vars.Nodup

/-- The term is a variable. -/
def IsVar : Tm F V → Prop
  | .var _ => True
  | .app _ _ => False

/-- A substitution that `l` sends to `u` when `l` matches `u`: each variable is mapped to the
subterm of `u` at its first position in `l` (and to `ω` if it does not occur in `l`). -/
def matchSubst [DecidableEq V] (l : Tm F V) (u : Pat F) (x : V) : Pat F :=
  match l.varPos.find? (fun a => decide (a.1 = x)) with
  | some a => (u.at a.2).getD .omega
  | none => .omega

end Tm

/-! ## Rewrite rules and the rewrite relation -/

/-- A rewrite rule `ℓ → r`, possibly with a condition `cond`: a test on the instance `ℓσ` of the
left-hand side that must hold for the rule to apply. `none` is an unconditional rule. -/
structure Rule (F V : Type) where
  lhs : Tm F V
  rhs : Tm F V
  cond : Option (Pat F → Bool) := none

/-- A well-formed rule: the left-hand side is a pattern (not a variable), both sides respect the
arities, and every variable of the right-hand side occurs in the left-hand side. -/
def Rule.WF (ar : F → ℕ) (r : Rule F V) : Prop :=
  ¬ r.lhs.IsVar ∧ r.lhs.WF ar ∧ r.rhs.WF ar ∧ ∀ x ∈ r.rhs.vars, x ∈ r.lhs.vars

/-- The condition of `r` holds for the instance `u` of its left-hand side. -/
def Rule.holds (r : Rule F V) (u : Pat F) : Bool :=
  match r.cond with
  | none => true
  | some c => c u

mutual

/-- `t[u]_p`: replace the subterm of `t` at position `p` by `u` (no change if `p ∉ D(t)`). -/
def replace : Pat F → Position → Pat F → Pat F
  | _, [], u => u
  | .omega, _ :: _, _ => .omega
  | .app f args, i :: p, u => .app f (replaceArgs args i p u)

/-- `replace` in argument `i` of an argument list (arguments are numbered from `1`). -/
def replaceArgs : List (Pat F) → ℕ → Position → Pat F → List (Pat F)
  | [], _, _, _ => []
  | ts, 0, _, _ => ts
  | t :: ts, 1, p, u => replace t p u :: ts
  | t :: ts, i + 2, p, u => t :: replaceArgs ts (i + 1) p u

end

variable {ι : Type}

/-- `t →(ℓ→r)@p t'` for rule `R i = ℓ → r`: `t|p = ℓσ` for some substitution `σ`, the condition of
the rule holds for `ℓσ`, and `t' = t[rσ]_p`. -/
def RewritesAt (R : ι → Rule F V) (t : Pat F) (i : ι) (p : Position) (t' : Pat F) : Prop :=
  ∃ σ : V → Pat F, t.at p = some ((R i).lhs.subst σ) ∧ (R i).holds ((R i).lhs.subst σ) = true ∧
    t' = replace t p ((R i).rhs.subst σ)

/-- The rewrite relation `t → t'` of `R`. -/
def Step (R : ι → Rule F V) (t t' : Pat F) : Prop := ∃ i p, RewritesAt R t i p t'

/-- `t →* t'`. -/
abbrev Steps (R : ι → Rule F V) : Pat F → Pat F → Prop := Relation.ReflTransGen (Step R)

/-- `t[(ℓ → r)@p]`: rewrite `t` with rule `i` at `p`, using `Tm.matchSubst` for the substitution. -/
def contract [DecidableEq V] (R : ι → Rule F V) (t : Pat F) (i : ι) (p : Position) : Pat F :=
  match t.at p with
  | some u => replace t p ((R i).rhs.subst ((R i).lhs.matchSubst u))
  | none => t

/-! ## Non-linear patterns (Section 6) -/

/-- `t` is consistent with `π(ℓ)`: positions of `ℓ` that carry the same variable carry equal subterms
of `t`. -/
def Consistent (l : Tm F V) (t : Pat F) : Prop :=
  ∀ a ∈ l.varPos, ∀ b ∈ l.varPos, a.1 = b.1 → t.at a.2 = t.at b.2

variable [DecidableEq F]

/-- `t` pre-matches `ℓ`: `t` has the head symbols of `ℓ` at the non-variable positions of `ℓ`. -/
def PreMatches (l : Tm F V) (t : Pat F) : Prop := l.toPat.Matches t []

instance [DecidableEq V] (l : Tm F V) (t : Pat F) : Decidable (Consistent l t) :=
  inferInstanceAs (Decidable (∀ a ∈ l.varPos, ∀ b ∈ l.varPos, a.1 = b.1 → t.at a.2 = t.at b.2))

section Checks

variable [DecidableEq V]

/-- A rule is *guarded* if its matches need a check before it can be applied: its left-hand side is
non-linear, or it has a condition. The other rules are handled as in Algorithm 1. -/
def Rule.guarded (r : Rule F V) : Bool := !decide r.lhs.vars.Nodup || r.cond.isSome

/-- `i@p`: the rule `R i` at a position, as `At` is a pattern at a position. It is a redex or a
pre-match, depending on the set it is in. -/
structure RuleAt (ι : Type) where
  /-- The index `i` of the rule. -/
  rule : ι
  /-- The position `p`. -/
  pos : Position
deriving DecidableEq

/-- The check of a pre-match `(i, p)` (line 14): `t|p` is consistent with `π(ℓ)` and the condition of
the rule holds for `t|p`. -/
def sideCheck (R : ι → Rule F V) (t : Pat F) (r : RuleAt ι) : Bool :=
  match t.at r.pos with
  | some u => decide (Consistent (R r.rule).lhs u) && (R r.rule).holds u
  | none => false

/-- The variable positions of a rule whose subterms its check depends on: the positions of the
repeated variables (the sets `P ∈ π(ℓ)` with `|P| ≥ 2`), and for a conditional rule all of them. -/
def sensitive (r : Rule F V) : List Position :=
  (r.lhs.varPos.filter fun a =>
    r.cond.isSome || decide (2 ≤ (r.lhs.varPos.filter fun b => decide (b.1 = a.1)).length)).map
    Prod.snd

end Checks

/-! ## Configuration trees (Section 3.1) -/

/-- A configuration tree: a bud `B(s, p)`, or a node `N(s, p, cts)`. The successors `cts` of a node
are given by the set `succ` of their root configurations and the subtree `kids c` for each `c` in
`succ` (`kids` is irrelevant outside `succ`). -/
inductive CT (F : Type) where
  | bud (s : State F) (p : Position) : CT F
  | node (s : State F) (p : Position) (succ : Finset (Config F))
      (kids : Config F → CT F) : CT F

namespace CT

/-- The configuration at the root. -/
def root : CT F → Config F
  | .bud s p => ⟨s, p⟩
  | .node s p _ _ => ⟨s, p⟩

/-- `nodes(ct)`: the configurations of the nodes. -/
def nodes : CT F → Finset (Config F)
  | .bud _ _ => ∅
  | .node s p succ kids => insert ⟨s, p⟩ (succ.biUnion fun c => (kids c).nodes)

/-- `buds(ct)`: the configurations of the buds. -/
def buds : CT F → Finset (Config F)
  | .bud s p => {⟨s, p⟩}
  | .node _ _ succ kids => succ.biUnion fun c => (kids c).buds

end CT

variable (P : Position → F → Goal F → Goal F → Prop) [∀ l f, DecidableRel (P l f)]
  (ar : F → ℕ) (Ls : Finset (Pat F)) (L : State F → Position)

/-- The configurations `(s', p.p')` for `(s', p') ∈ δ(s, f)`: the successors of a node `(s, p)` that
observed `f`. -/
def successors (s : State F) (p : Position) (f : F) : Finset (Config F) :=
  (deltaBy P ar Ls s (L s) f).image fun n => ⟨n.state, p ++ n.pos⟩

/-- `grow(ct, s, p, t)`: turn the bud `c = (s, p)` into a node whose successors are buds, one for every
successor of `c` after observing `hd(t|p.L(s))`. -/
def CT.grow (t : Pat F) (c : Config F) : CT F → CT F
  | .bud s p =>
    if ⟨s, p⟩ = c then
      match headAt t (p ++ L s) with
      | some f => .node s p (successors P ar Ls L s p f) fun d => .bud d.state d.pos
      | none => .node s p ∅ fun d => .bud d.state d.pos
    else .bud s p
  | .node s p succ kids => .node s p succ fun d => (kids d).grow t c

/-- `prune(ct, q)`: replace the node `(s, p)` with `p.L(s) = q` by the bud `(s, p)`. -/
def CT.prune (q : Position) : CT F → CT F
  | .bud s p => .bud s p
  | .node s p succ kids =>
    if p ++ L s = q then .bud s p else .node s p succ fun d => (kids d).prune q

/-- `nodes(ct[q])`: the nodes of the subtree whose root `(s, p)` has `p.L(s) = q` (none if there is
no such subtree). -/
def CT.subNodes (q : Position) : CT F → Finset (Config F)
  | .bud _ _ => ∅
  | .node s p succ kids =>
    if p ++ L s = q then (CT.node s p succ kids).nodes else succ.biUnion fun d => (kids d).subNodes q

/-- `ct ⊑ completed(s, p, t)`: `ct` is a fragment of the completed configuration tree of `t` from the
configuration `(s, p)`. A bud is a fragment of every tree with the same root; a node observed the head
symbol of `t` at `p.L(s)` and its successors are fragments from the successors given by `δ`. -/
inductive FragmentAt (t : Pat F) : Config F → CT F → Prop
  | bud (s : State F) (p : Position) : FragmentAt t ⟨s, p⟩ (.bud s p)
  | node (s : State F) (p : Position) (f : F) (kids : Config F → CT F) :
      headAt t (p ++ L s) = some f →
      (∀ d ∈ successors P ar Ls L s p f, FragmentAt t d (kids d)) →
      FragmentAt t ⟨s, p⟩ (.node s p (successors P ar Ls L s p f) kids)

/-- `ct ⊑ completed(t)`. -/
def IsFragment (t : Pat F) (ct : CT F) : Prop := FragmentAt P ar Ls L t ⟨initial Ls, []⟩ ct

/-! ## Rules as the output of the automaton -/

variable [Fintype ι] [DecidableEq ι]

/-- The left-hand sides of `R` as patterns: the set `L` that the automaton is built for. -/
def lhss (R : ι → Rule F V) : Finset (Pat F) := Finset.univ.image fun i => (R i).lhs.toPat

/-- `matches(s, p, t)` with rules in place of patterns: the redexes `(i, p.q)` for the rules `i`
whose left-hand side is a pattern `ℓ` with `ℓ@q ∈ η(s, hd(t|p.L(s)))`. -/
def ruleMatches (R : ι → Rule F V) (t : Pat F) (c : Config F) : Finset (RuleAt ι) :=
  match headAt t (c.pos ++ L c.state) with
  | some f => (eta ar c.state (L c.state) f).biUnion fun a =>
      (Finset.univ.filter fun i => (R i).lhs.toPat = a.pat).image fun i => ⟨i, c.pos ++ a.pos⟩
  | none => ∅

end MercLib.Sabre
