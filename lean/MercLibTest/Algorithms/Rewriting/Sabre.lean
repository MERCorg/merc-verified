import MercLib.Algorithms.Rewriting.Sabre
import MercLib.Theory.Rewriting.SetAutomatonPartition
import MercLib.Theory.Rewriting.Proofs.SetAutomaton_Proofs
import Mathlib.Tactic.FinCases

/-!
# Tests for `MercLib.Algorithms.Rewriting.Sabre`

Runs Algorithms 1 and 2 of Bouwman and Erkens on the rewrite systems of Examples 8 and 9 of the
paper, and on a conditional rule, with an outermost strategy and an innermost one. The strategies
pick the bud or redex at the least (respectively greatest) position.
-/

namespace MercLibTest.Sabre

open MercLib.SetAutomaton MercLib.Sabre

/-- The element of a singleton set. -/
def single? {α : Type} (s : Finset α) : Option α :=
  Quot.lift (fun l : List α => match l with | [a] => some a | _ => none)
    (by
      intro a b h
      have h : a.Perm b := h
      rcases a with _ | ⟨x, _ | ⟨y, a⟩⟩
      · rw [List.nil_perm.1 h]
      · rw [← List.singleton_perm.1 h]
      · rcases b with _ | ⟨u, _ | ⟨w, b⟩⟩
        · exact absurd h.length_eq (by simp)
        · exact absurd h.length_eq (by simp)
        · rfl) s.val

/-- The element of `s` with the least (or greatest) key, if the key is injective on `s`. -/
def pickBy {α : Type} [DecidableEq α] (key : α → List ℕ) (least : Bool) (s : Finset α) :
    Option α :=
  let ks := (s.image key).sort (· ≤ ·)
  match (if least then ks.head? else ks.getLast?) with
  | some k => single? (s.filter fun a => key a = k)
  | none => none

/-- A strategy for both algorithms: check first, then rewrite a redex, then grow a bud; among these
the one at the least position (`outer`) or the greatest one. -/
def strategy {F : Type} [DecidableEq F] (L : State F → Position) (outer : Bool) {n : ℕ}
    (ct : CT F) (am reds : Finset (RuleAt (Fin n))) : Action F (Fin n) :=
  match pickBy (fun r => r.pos ++ [r.rule.val]) outer am with
  | some r => .check r
  | none =>
    match pickBy (fun r => r.pos ++ [r.rule.val]) outer reds with
    | some r => .rewrite r
    | none =>
      match pickBy (fun c => c.pos ++ L c.state) outer ct.buds with
      | some c => .grow c
      | none => .grow ⟨∅, []⟩

/-- The function symbols of the examples. -/
inductive Sym | ite | not | tt | ff | f | h | a | g | b | c
  deriving DecidableEq

/-- The arities. -/
def ar : Sym → ℕ
  | .ite => 3
  | .f => 3
  | .not | .h | .g => 1
  | .tt | .ff | .a | .b | .c => 0

/-- The variables of the rules. -/
inductive Var | vx | vy
  deriving DecidableEq

/-- A state labelling: the least position of the obligations of the root goals. -/
def L (s : State Sym) : Position :=
  ((s.filter fun g => g.announcement.pos = []).biUnion fun g =>
    pos g.obligations).sort (· ≤ ·) |>.headD []

abbrev v (z : Var) : Tm Sym Var := .var z
abbrev T (s : Sym) (args : List (Tm Sym Var)) : Tm Sym Var := .app s args
abbrev G (s : Sym) (args : List (Pat Sym)) : Pat Sym := .app s args

/-- Run Algorithm 1 with merc's partition and the outermost or innermost strategy. -/
def run1 {n : ℕ} (R : Fin n → Rule Sym Var) (outer : Bool) (t : Pat Sym) : Option (Pat Sym) :=
  normalize (MercDepends ar (lhss R)) ar L R (fun ct reds => strategy L outer ct ∅ reds) 200 t

/-- Run Algorithm 2 with merc's partition and the outermost or innermost strategy. -/
def run2 {n : ℕ} (R : Fin n → Rule Sym Var) (outer : Bool) (t : Pat Sym) : Option (Pat Sym) :=
  normalizeNonLinear (MercDepends ar (lhss R)) ar L R (strategy L outer) 200 t

/-! ## Example 8: `if` and `not` -/

/-- The rewrite system `R_if` of Example 8. -/
def Rif : Fin 5 → Rule Sym Var := fun i => List.get [
  ⟨T .ite [T .tt [], v .vx, v .vy], v .vx, none⟩,
  ⟨T .ite [T .ff [], v .vx, v .vy], v .vy, none⟩,
  ⟨T .not [T .tt []], T .ff [], none⟩,
  ⟨T .not [T .ff []], T .tt [], none⟩,
  ⟨T .not [T .not [v .vx]], v .vx, none⟩] i

/-- `if(not(not(true)), false, true)`, the term of Figure 4. -/
def tIf : Pat Sym := G .ite [G .not [G .not [G .tt []]], G .ff [], G .tt []]

#guard run1 Rif true tIf == some (G .ff [])
#guard run1 Rif false tIf == some (G .ff [])
#guard run2 Rif true tIf == some (G .ff [])
#guard run1 Rif true (G .not [G .ite [G .ff [], G .tt [], G .not [G .tt []]]]) == some (G .tt [])

/-! ## Example 9: non-linear rules -/

/-- The rewrite system of Example 9. -/
def Rnl : Fin 4 → Rule Sym Var := fun i => List.get [
  ⟨T .f [v .vx, v .vx, v .vy], v .vy, none⟩,
  ⟨T .f [v .vx, v .vy, v .vy], v .vx, none⟩,
  ⟨T .f [v .vx, v .vy, v .vx], v .vx, none⟩,
  ⟨T .h [T .a []], T .a [], none⟩] i

/-- `f(a, h(a), h(a))`. -/
def tNl : Pat Sym := G .f [G .a [], G .h [G .a []], G .h [G .a []]]

#guard run2 Rnl true tNl == some (G .a [])
#guard run2 Rnl false tNl == some (G .a [])
#guard run2 Rnl true (G .f [G .b [], G .c [], G .h [G .b []]]) ==
  some (G .f [G .b [], G .c [], G .h [G .b []]])

/-! ## A conditional rule -/

/-- `g(x) → a` if the argument is `b`, and `h(x) → g(x)`. -/
def Rcond : Fin 2 → Rule Sym Var := fun i => List.get [
  ⟨T .g [v .vx], T .a [], some fun u => u == G .g [G .b []]⟩,
  ⟨T .h [v .vx], T .g [v .vx], none⟩] i

#guard run2 Rcond true (G .h [G .b []]) == some (G .a [])
#guard run2 Rcond false (G .h [G .c []]) == some (G .g [G .c []])
#guard run2 Rcond true (G .f [G .h [G .b []], G .h [G .c []], G .g [G .b []]]) ==
  some (G .f [G .a [], G .g [G .c []], G .a []])

/-! ## Non-vacuity -/

/-- The labelling of the tests picks an obligation position of a root goal. -/
theorem L_local : LocallyAdmissible L := by
  rintro s ⟨g, hg, hr, hne⟩
  have hmem : L s ∈ (s.filter fun g => g.announcement.pos = []).biUnion fun g =>
      pos g.obligations := by
    unfold L
    have : ((s.filter fun g => g.announcement.pos = []).biUnion fun g =>
        pos g.obligations).Nonempty :=
      ⟨_, Finset.mem_biUnion.2 ⟨g, Finset.mem_filter.2 ⟨hg, hr⟩,
        Finset.mem_image_of_mem At.pos hne.choose_spec⟩⟩
    obtain ⟨x, hx⟩ := this
    have hl : (((s.filter fun g => g.announcement.pos = []).biUnion fun g => pos g.obligations).sort
        (· ≤ ·)) ≠ [] := by
      intro h; have := (Finset.mem_sort (· ≤ ·)).2 hx; simp [h] at this
    obtain ⟨a, l, he⟩ := List.exists_cons_of_ne_nil hl
    have ha := (Finset.mem_sort (α := Position) (· ≤ ·)).1 (he ▸ List.mem_cons_self)
    rw [he]; exact ha
  obtain ⟨g', hg', hl⟩ := Finset.mem_biUnion.1 hmem
  exact ⟨g', (Finset.mem_filter.1 hg').1, (Finset.mem_filter.1 hg').2, hl⟩

/-- Non-vacuity of the hypotheses of Algorithm 1: `R_if` with merc's partition and the labelling `L`
is a `LinearSystem`. -/
theorem Rif_linear : LinearSystem (MercDepends ar (lhss Rif)) ar L Rif := by
  have hp : ∀ l ∈ lhss Rif, l ≠ .omega ∧ l.WF ar := by
    simp only [lhss, Finset.mem_image]
    rintro _ ⟨i, -, rfl⟩
    fin_cases i <;> simp [Rif, Tm.toPat, Tm.toPatArgs, Pat.WF, Pat.WFArgs, ar]
  refine ⟨mercPartitionAdmissible ar _, admissibleOfLocal _ ar _ (mercPartitionAdmissible ar _)
    ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩ hp L L_local, ⟨0⟩, ?_⟩
  intro i
  fin_cases i <;> simp [Rif, Rule.WF, Tm.WF, Tm.WFArgs, Tm.vars, Tm.varsArgs, Tm.Linear,
    Tm.IsVar, ar]

/-- A strategy that grows some bud, else rewrites some redex. -/
noncomputable def anySelect {F ι : Type} [DecidableEq F] (ct : CT F)
    (reds : Finset (RuleAt ι)) : Action F ι :=
  if h : ct.buds.Nonempty then .grow h.choose
  else if h : reds.Nonempty then .rewrite h.choose else .grow ⟨∅, []⟩

/-- Non-vacuity of `ValidSelect1`. -/
theorem anySelect_valid : ValidSelect1 (F := Sym) (ι := Fin 5) anySelect := by
  intro ct reds h
  unfold anySelect
  split_ifs with hb hr
  · exact .inl ⟨_, hb.choose_spec, rfl⟩
  · exact .inr ⟨_, hr.choose_spec, rfl⟩
  · exact absurd (h.resolve_left hb) hr

/-- Non-vacuity of the hypotheses of Algorithm 2: the non-linear system of Example 9 is a
`RewriteSystem`. -/
theorem Rnl_system : RewriteSystem (MercDepends ar (lhss Rnl)) ar L Rnl := by
  have hp : ∀ l ∈ lhss Rnl, l ≠ .omega ∧ l.WF ar := by
    simp only [lhss, Finset.mem_image]
    rintro _ ⟨i, -, rfl⟩
    fin_cases i <;> simp [Rnl, Tm.toPat, Tm.toPatArgs, Pat.WF, Pat.WFArgs, ar]
  refine ⟨mercPartitionAdmissible ar _, admissibleOfLocal _ ar _ (mercPartitionAdmissible ar _)
    ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩ hp L L_local, ⟨0⟩, ?_⟩
  intro i
  fin_cases i <;> simp [Rnl, Rule.WF, Tm.WF, Tm.WFArgs, Tm.vars, Tm.varsArgs, Tm.IsVar, ar]

end MercLibTest.Sabre
