module

public import MercLib.Theory.Rewriting.ConfigTree

@[expose] public section

/-!
# Rewriting based on set automaton matching

The rewrite procedures of [M. Bouwman and R. Erkens, *Term Rewriting Based on Set Automaton
Matching*][Bouwman2023], on top of `MercLib.Theory.Rewriting.ConfigTree`.

- **Algorithm 1** (`normalize`, Section 5) rewrites with a left-linear rewrite system. It interleaves
  growing the configuration tree with rewriting a redex found so far, and after a rewrite at `p` it
  prunes the tree at the configuration that inspected `p`, keeping the matching work done elsewhere.
- **Algorithm 2** (`normalizeNonLinear`, Section 6) also supports non-linear left-hand sides: a
  pre-match of a non-linear rule is *ambiguous* until its consistency is checked, and a rewrite
  re-checks the enabled and disabled pre-matches whose repeated variables lie above it (`Update`).
  It is extended here with **conditional rules**, which the paper leaves to the implementation
  (Section 7): a conditional rule is treated like a non-linear one, its check also evaluates the
  condition, and every one of its variable positions counts as repeated. Without conditional rules
  this is exactly Algorithm 2 of the paper.

Both procedures take a strategy `select` that picks the next action among the available ones, and
both are stated for every strategy that always picks an available action. A procedure is described
twice: as a transition relation (`Step1`, `Step2`), for the invariants of Lemmas 2 and 3, and as a
loop in `do` notation (`normalize`, `normalizeNonLinear`), for Corollaries 1 and 2 and for
termination. The loops are transcribed line by line; the line numbers of the paper are in the
comments.

**Modelling choice.** The `while` loops of the paper are `for` loops with a bound `fuel` on the
number of iterations, and return `none` when they run out of it. Rewriting need not terminate, and
Corollaries 1 and 2 also cover the runs that do terminate on a term with an infinite rewrite
sequence. The value of a diverging `while` loop is arbitrary in Lean, so with such a loop these
partial correctness claims could not be proved.

## Main definitions

- `Action`: grow a bud, check an ambiguous pre-match, or rewrite a redex.
- `Conf1`, `init1`, `Step1`, `Inv1`, `normalize`: Algorithm 1.
- `Conf2`, `init2`, `Step2`, `Inv2`, `normalizeNonLinear`: Algorithm 2 with conditions.

## Main claims

- `LinearInvariant` (Lemma 2), `LinearCorrect` (Corollary 1), `LinearTerminates`.
- `NonLinearInvariant` (Lemma 3), `NonLinearCorrect` (Corollary 2), `NonLinearTerminates`.

The termination claims are not in the paper: for a ground term without infinite rewrite sequences,
every strategy reaches the end of the loop.

## References

* [M. Bouwman and R. Erkens, *Term Rewriting Based on Set Automaton Matching*][Bouwman2023]
-/

namespace MercLib.Sabre

open SetAutomaton

variable {F V ι : Type} [DecidableEq F] [DecidableEq V] [Fintype ι] [DecidableEq ι]

/-- An action chosen by a strategy: grow the bud `c`, check the ambiguous pre-match `r`, or rewrite
with the redex `r`. -/
inductive Action (F ι : Type) where
  | grow (c : State F × Position)
  | check (r : ι × Position)
  | rewrite (r : ι × Position)

variable (P : Position → F → Goal F → Goal F → Prop) [∀ l f, DecidableRel (P l f)]
  (ar : F → ℕ) (L : State F → Position) (R : ι → Rule F V)

/-! ## Algorithm 1: left-linear rewrite systems -/

/-- The variables of Algorithm 1: the term `t`, the redexes `reds` and the configuration tree `ct`. -/
structure Conf1 (F ι : Type) where
  term : Pat F
  reds : Finset (ι × Position)
  ct : CT F

/-- Lines 2–4 of Algorithm 1. -/
def init1 (t₀ : Pat F) : Conf1 F ι := ⟨t₀, ∅, .bud (initial (lhss R)) []⟩

/-- One iteration of the loop of Algorithm 1 (lines 6–13), for any choice of the action. -/
inductive Step1 : Conf1 F ι → Conf1 F ι → Prop
  /-- Grow a bud (lines 8–9). -/
  | grow {t : Pat F} {reds : Finset (ι × Position)} {ct : CT F} {c : State F × Position} :
      c ∈ ct.buds →
      Step1 ⟨t, reds, ct⟩
        ⟨t, reds ∪ ruleMatches ar L R t c, ct.grow P ar (lhss R) L t c⟩
  /-- Rewrite a redex (lines 11–13). -/
  | rewrite {t : Pat F} {reds : Finset (ι × Position)} {ct : CT F} {r : ι × Position} :
      r ∈ reds →
      Step1 ⟨t, reds, ct⟩
        ⟨contract R t r.1 r.2, reds \ (ct.subNodes L r.2).biUnion (ruleMatches ar L R t),
          ct.prune L r.2⟩

/-- The invariant of Lemma 2: `t₀ →* t`, `ct ⊑ completed(t)`, and `reds` are the matches of the nodes
of `ct`. -/
def Inv1 (t₀ : Pat F) (σ : Conf1 F ι) : Prop :=
  Steps R t₀ σ.term ∧ IsFragment P ar (lhss R) L σ.term σ.ct ∧
    σ.reds = σ.ct.nodes.biUnion (ruleMatches ar L R σ.term)

/-- Algorithm 1 with at most `fuel` iterations: `some t` if the loop ends with `t`, `none` if it runs
out of iterations. `select` chooses the action from `buds(ct) ∪ reds`. -/
def normalize (select : CT F → Finset (ι × Position) → Action F ι) (fuel : ℕ) (t₀ : Pat F) :
    Option (Pat F) := Id.run do
  let mut t := t₀                                                           --  2
  let mut reds : Finset (ι × Position) := ∅                                 --  3
  let mut ct : CT F := .bud (initial (lhss R)) []                           --  4
  for _ in List.range fuel do
    if ct.buds = ∅ ∧ reds = ∅ then                                          --  5
      return some t
    match select ct reds with                                               --  6
    | .grow c =>                                                            --  7
      ct := ct.grow P ar (lhss R) L t c                                     --  8
      reds := reds ∪ ruleMatches ar L R t c                                 --  9
    | .rewrite r =>                                                         -- 10
      reds := reds \ (ct.subNodes L r.2).biUnion (ruleMatches ar L R t)     -- 11
      ct := ct.prune L r.2                                                  -- 12
      t := contract R t r.1 r.2                                             -- 13
    | .check _ => pure ()  -- never selected: there are no ambiguous pre-matches
  return none

/-- A strategy for Algorithm 1 selects from `buds(ct) ∪ reds` whenever that set is non-empty. -/
def ValidSelect1 (select : CT F → Finset (ι × Position) → Action F ι) : Prop :=
  ∀ ct reds, (ct.buds.Nonempty ∨ reds.Nonempty) →
    (∃ c ∈ ct.buds, select ct reds = .grow c) ∨ (∃ r ∈ reds, select ct reds = .rewrite r)

/-- The assumptions of Section 5: an admissible partition and state labelling, and a non-empty set
of well-formed, left-linear, unconditional rules. -/
def LinearSystem : Prop :=
  PartitionAdmissible P ∧ AdmissibleBy P ar (lhss R) L ∧ Nonempty ι ∧
    ∀ i, (R i).WF ar ∧ (R i).lhs.Linear ∧ (R i).cond = none

/-- **Lemma 2.** For a left-linear system and a ground term `t₀`, `Inv1` holds initially and is
maintained by every iteration of Algorithm 1. -/
def LinearInvariant : Prop :=
  LinearSystem P ar L R → ∀ t₀ : Pat F, t₀.Closed → t₀.WF ar →
    Inv1 P ar L R t₀ (init1 R t₀) ∧
      ∀ σ σ', Inv1 P ar L R t₀ σ → Step1 P ar L R σ σ' → Inv1 P ar L R t₀ σ'

/-- **Corollary 1.** For a left-linear system, a ground term `t₀` and a strategy that always selects
an available action: if Algorithm 1 returns `t`, then `t₀ →* t` and `t` is a normal form. -/
def LinearCorrect : Prop :=
  LinearSystem P ar L R → ∀ select, ValidSelect1 select →
    ∀ t₀ : Pat F, t₀.Closed → t₀.WF ar → ∀ fuel t, normalize P ar L R select fuel t₀ = some t →
      Steps R t₀ t ∧ Relation.Normal (Step R) t

/-- **Termination of Algorithm 1.** For a left-linear system, a ground term `t₀` that has no infinite
rewrite sequence, and a strategy that always selects an available action, Algorithm 1 returns a
term for some number of iterations. -/
def LinearTerminates : Prop :=
  LinearSystem P ar L R → ∀ select, ValidSelect1 select →
    ∀ t₀ : Pat F, t₀.Closed → t₀.WF ar → Acc (fun a b => Step R b a) t₀ →
      ∃ fuel, (normalize P ar L R select fuel t₀).isSome

/-! ## Algorithm 2: non-linear and conditional rewrite systems -/

/-- `matches_L(s, p, t)`: the matches of the rules that are not guarded. -/
def matchesL (t : Pat F) (c : State F × Position) : Finset (ι × Position) :=
  (ruleMatches ar L R t c).filter fun r => !(R r.1).guarded

/-- `matches_NL(s, p, t)`: the matches of the guarded rules. -/
def matchesNL (t : Pat F) (c : State F × Position) : Finset (ι × Position) :=
  (ruleMatches ar L R t c).filter fun r => (R r.1).guarded

/-- The variables of Algorithm 2: the term, the linear redexes, the ambiguous, disabled and enabled
pre-matches, and the configuration tree. -/
structure Conf2 (F ι : Type) where
  term : Pat F
  redsL : Finset (ι × Position)
  am : Finset (ι × Position)
  dis : Finset (ι × Position)
  en : Finset (ι × Position)
  ct : CT F

/-- Lines 2–5 of Algorithm 2. -/
def init2 (t₀ : Pat F) : Conf2 F ι := ⟨t₀, ∅, ∅, ∅, ∅, .bud (initial (lhss R)) []⟩

/-- `rem` of `Update` (lines 27–28): the pre-matches `(i, q)` with a sensitive variable position `q'`
such that `q.q'` is above (a prefix of) the rewritten position `p`. -/
def remAt (X : Finset (ι × Position)) (p : Position) : Finset (ι × Position) :=
  X.filter fun m => decide (∃ q' ∈ sensitive (R m.1), m.2 ++ q' <+: p)

/-- The result of applying the redex `r` (lines 19–22, with `Update` on lines 25–31). -/
def rewrite2 (σ : Conf2 F ι) (r : ι × Position) : Conf2 F ι :=
  let sub := σ.ct.subNodes L r.2
  let gone := sub.biUnion (matchesNL ar L R σ.term)
  let en := σ.en \ gone
  let dis := σ.dis \ gone
  let rem := remAt R (en ∪ dis) r.2
  { term := contract R σ.term r.1 r.2
    redsL := σ.redsL \ sub.biUnion (matchesL ar L R σ.term)
    am := (σ.am \ gone) ∪ rem
    dis := dis \ rem
    en := en \ rem
    ct := σ.ct.prune L r.2 }

/-- One iteration of the loop of Algorithm 2 (lines 7–22), for any choice of the action. -/
inductive Step2 : Conf2 F ι → Conf2 F ι → Prop
  /-- Grow a bud (lines 9–11). -/
  | grow {σ : Conf2 F ι} {c : State F × Position} : c ∈ σ.ct.buds →
      Step2 σ { σ with
        redsL := σ.redsL ∪ matchesL ar L R σ.term c
        am := σ.am ∪ matchesNL ar L R σ.term c
        ct := σ.ct.grow P ar (lhss R) L σ.term c }
  /-- Check an ambiguous pre-match (lines 13–17). -/
  | check {σ : Conf2 F ι} {r : ι × Position} : r ∈ σ.am →
      Step2 σ (if sideCheck R σ.term r then { σ with am := σ.am.erase r, en := insert r σ.en }
        else { σ with am := σ.am.erase r, dis := insert r σ.dis })
  /-- Rewrite with a linear redex or an enabled pre-match (lines 19–22). -/
  | rewrite {σ : Conf2 F ι} {r : ι × Position} : r ∈ σ.redsL ∪ σ.en →
      Step2 σ (rewrite2 ar L R σ r)

/-- The invariant of Lemma 3, with the nodes of `ct` for its configurations: `t₀ →* t`,
`ct ⊑ completed(t)`, `redsL` and `am ∪ dis ∪ en` are the matches of the nodes of `ct`, the sets
`am`, `dis` and `en` are pairwise disjoint, and the pre-matches in `en` pass their check and those
in `dis` fail it. (`redsL` is disjoint from the others by construction.) -/
def Inv2 (t₀ : Pat F) (σ : Conf2 F ι) : Prop :=
  Steps R t₀ σ.term ∧ IsFragment P ar (lhss R) L σ.term σ.ct ∧
    σ.redsL = σ.ct.nodes.biUnion (matchesL ar L R σ.term) ∧
    σ.am ∪ σ.dis ∪ σ.en = σ.ct.nodes.biUnion (matchesNL ar L R σ.term) ∧
    Disjoint σ.am σ.dis ∧ Disjoint σ.am σ.en ∧ Disjoint σ.dis σ.en ∧
    (∀ r ∈ σ.en, ∃ u, σ.term.at r.2 = some u ∧ Consistent (R r.1).lhs u ∧ (R r.1).holds u) ∧
    (∀ r ∈ σ.dis, ∀ u, σ.term.at r.2 = some u → ¬ (Consistent (R r.1).lhs u ∧ (R r.1).holds u))

/-- Algorithm 2 with at most `fuel` iterations. `select` chooses the action from
`buds(ct) ∪ am ∪ (redsL ∪ en)`; its arguments are `ct`, `am` and `redsL ∪ en`. -/
def normalizeNonLinear
    (select : CT F → Finset (ι × Position) → Finset (ι × Position) → Action F ι) (fuel : ℕ)
    (t₀ : Pat F) : Option (Pat F) := Id.run do
  let mut t := t₀                                                           --  2
  let mut redsL : Finset (ι × Position) := ∅                                --  3
  let mut am : Finset (ι × Position) := ∅                                   --  4
  let mut dis : Finset (ι × Position) := ∅
  let mut en : Finset (ι × Position) := ∅
  let mut ct : CT F := .bud (initial (lhss R)) []                           --  5
  for _ in List.range fuel do
    if ct.buds = ∅ ∧ redsL = ∅ ∧ en = ∅ ∧ am = ∅ then                       --  6
      return some t
    match select ct am (redsL ∪ en) with                                    --  7
    | .grow c =>                                                            --  8
      ct := ct.grow P ar (lhss R) L t c                                     --  9
      redsL := redsL ∪ matchesL ar L R t c                                  -- 10
      am := am ∪ matchesNL ar L R t c                                       -- 11
    | .check r =>                                                           -- 12
      am := am.erase r                                                      -- 13
      if sideCheck R t r then                                               -- 14
        en := insert r en                                                   -- 15
      else                                                                  -- 16
        dis := insert r dis                                                 -- 17
    | .rewrite r =>                                                         -- 18
      let sub := ct.subNodes L r.2
      redsL := redsL \ sub.biUnion (matchesL ar L R t)                      -- 19
      -- `Update(am, dis, en, ct, t, p)`                                    -- 20
      let gone := sub.biUnion (matchesNL ar L R t)
      en := en \ gone                                                       -- 25
      dis := dis \ gone                                                     -- 26
      let rem := remAt R (en ∪ dis) r.2                                     -- 27-28
      en := en \ rem                                                        -- 29
      dis := dis \ rem                                                      -- 30
      am := (am \ gone) ∪ rem                                               -- 31
      ct := ct.prune L r.2                                                  -- 21
      t := contract R t r.1 r.2                                             -- 22
  return none

/-- A strategy for Algorithm 2 selects from `buds(ct) ∪ am ∪ (redsL ∪ en)` whenever that set is
non-empty. -/
def ValidSelect2
    (select : CT F → Finset (ι × Position) → Finset (ι × Position) → Action F ι) : Prop :=
  ∀ ct am reds, (ct.buds.Nonempty ∨ am.Nonempty ∨ reds.Nonempty) →
    (∃ c ∈ ct.buds, select ct am reds = .grow c) ∨ (∃ r ∈ am, select ct am reds = .check r) ∨
      (∃ r ∈ reds, select ct am reds = .rewrite r)

/-- The assumptions of Section 6, with conditions: an admissible partition and state labelling, and
a non-empty set of well-formed rules. -/
def RewriteSystem : Prop :=
  PartitionAdmissible P ∧ AdmissibleBy P ar (lhss R) L ∧ Nonempty ι ∧ ∀ i, (R i).WF ar

/-- **Lemma 3**, with conditions. For a ground term `t₀`, `Inv2` holds initially and is maintained by
every iteration of Algorithm 2. -/
def NonLinearInvariant : Prop :=
  RewriteSystem P ar L R → ∀ t₀ : Pat F, t₀.Closed → t₀.WF ar →
    Inv2 P ar L R t₀ (init2 R t₀) ∧
      ∀ σ σ', Inv2 P ar L R t₀ σ → Step2 P ar L R σ σ' → Inv2 P ar L R t₀ σ'

/-- **Corollary 2**, with conditions. For a ground term `t₀` and a strategy that always selects an
available action: if Algorithm 2 returns `t`, then `t₀ →* t` and `t` is a normal form, where a
conditional rule applies only where its condition holds. -/
def NonLinearCorrect : Prop :=
  RewriteSystem P ar L R → ∀ select, ValidSelect2 select →
    ∀ t₀ : Pat F, t₀.Closed → t₀.WF ar → ∀ fuel t,
      normalizeNonLinear P ar L R select fuel t₀ = some t →
      Steps R t₀ t ∧ Relation.Normal (Step R) t

/-- **Termination of Algorithm 2.** For a ground term `t₀` that has no infinite rewrite sequence and
a strategy that always selects an available action, Algorithm 2 returns a term for some number of
iterations. -/
def NonLinearTerminates : Prop :=
  RewriteSystem P ar L R → ∀ select, ValidSelect2 select →
    ∀ t₀ : Pat F, t₀.Closed → t₀.WF ar → Acc (fun a b => Step R b a) t₀ →
      ∃ fuel, (normalizeNonLinear P ar L R select fuel t₀).isSome

end MercLib.Sabre
