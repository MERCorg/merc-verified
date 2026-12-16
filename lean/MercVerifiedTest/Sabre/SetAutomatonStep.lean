import MercVerified.Sabre.Proofs.Transition_Proofs

/-!
# Tests for `MercVerified.Sabre.SetAutomatonStep`

1. **Non-vacuity.** The hypotheses of all eight specs (`PosComparableSpec`, `CommonPrefixLengthSpec`,
   `GreatestCommonPrefixSpec`, `RemovePrefixSpec`, `ComputeDerivativeSpec`, `DeriveTransitionSpec`,
   `DeriveTransitionRulesSpec`, `DeriveTransitionPreservesInvSpec`) hold together on concrete merc
   states (both `f(a) → a` with empty `eta` and `a → a` with non-empty `eta` at `arity = 0`), in
   the models of merc's terms and positions (`MercVerified/Code/`).
2. **Hypothesis necessity.**
   - `Dom` is needed (binders: `is_data_variable` is `false` while `toPat` reads them as `ω`, and
     `data_function_symbol` panics).
   - `n ≤ p.length` is needed in `RemovePrefixSpec` (`remove_prefix` fails when `n > p.length`).
   - `StepInv.distinct.1` (`Nodup` obligation positions) is needed: duplicating `a@[]` makes `eta`
     non-empty while `compute_derivative` returns `completed = []`.
   - `rules.val ≠ []` is needed in `DeriveTransitionSpec`: with `rules = []`, `deltaBy` has no
     destinations for `f(a)` when `f(a)` is discarded/completed, while merc still emits
     `InitialState` at `[1]`.
-/

namespace MercVerifiedTest.SetAutomatonStep

open Aeneas Aeneas.Std Result
open MercLib.SetAutomaton
open verified MercVerified.Sabre

/-- The constant `a : S`. -/
def a : DataFunctionSymbol := ⟨"a", "S"⟩

/-- The symbol `f : S → S`. -/
def f : DataFunctionSymbol := ⟨"f", "S -> S"⟩

/-- The arities: `f` is unary, every other symbol a constant. -/
def ar (g : DataFunctionSymbol) : ℕ := if g = f then 1 else 0

/-- The rule `f(a) → a`. -/
def rule : Rule :=
  { conditions := alloc.vec.Vec.from [] (by simp), lhs := .app (.sym f) [.sym a], rhs := .sym a }

/-- The root position. -/
def root : DataPosition := (⟨⟨[]⟩⟩ : merc_sabre.utilities.position.ExplicitPosition)

/-- The initial state of the rule `f(a) → a`: the goal `f(a)` at the root, announcing the rule
at the root. -/
def s0 : SAState where
  label := root
  match_goals := alloc.vec.Vec.from
    [{ obligations := alloc.vec.Vec.from [{ pattern := rule.lhs, position := root }] (by simp; scalar_tac)
       announcement := { rule := rule, position := root, symbols_seen := 0#usize } }]
    (by simp; scalar_tac)

/-- The rules. -/
def rules : Slice Rule := Slice.from [rule] (by simp; scalar_tac)

theorem toPos_root : toPos root = [] := rfl

theorem lhs_dom : Dom rule.lhs := by
  simp [rule, Dom, DomArgs]
  scalar_tac

theorem lhs_toPat : toPat rule.lhs = .app f [.app a []] := by
  simp [rule, toPat, toPatArgs]

theorem lhs_wf : toPat rule.lhs ≠ .omega ∧ (toPat rule.lhs).WF ar := by
  rw [lhs_toPat]
  refine ⟨by simp, ?_⟩
  simp [Pat.WF, Pat.WFArgs, ar, a, f]

theorem stepInv : StepInv ar s0 where
  below := by simp [s0, toPos_root, Position.Below]
  distinct := by simp [s0, toPos_root]
  wf := by
    simp only [s0, alloc.vec.Vec.from_val, List.mem_singleton, forall_eq]
    exact ⟨⟨lhs_dom, lhs_wf⟩, ⟨lhs_dom, lhs_wf⟩⟩
  label := by simp [s0, toPos_root]
  comparable_label := by simp [s0, toPos_root]
  bounded := by
    simp only [s0, alloc.vec.Vec.from_val, List.mem_singleton, forall_eq, Bounded, GoalBounded]
    simp [root, smallvec.SmallVec.toList]
    scalar_tac

theorem small : MercVerified.Sabre.Small s0 1#usize := by
  simp only [MercVerified.Sabre.Small, s0, toPos_root, alloc.vec.Vec.from_val, List.mem_singleton, forall_eq]
  simp
  scalar_tac

theorem transitionSmall : TransitionSmall s0 1#usize rules := by
  simp only [TransitionSmall, s0, rules, alloc.vec.Vec.from_val, Slice.from_val]
  simp
  scalar_tac

theorem rules_ok : ∀ r ∈ rules.val, Dom r.lhs ∧ toPat r.lhs ≠ .omega ∧ (toPat r.lhs).WF ar := by
  simp only [rules, Slice.from_val, List.mem_singleton, forall_eq]
  exact ⟨lhs_dom, lhs_wf⟩

theorem reachableInv : ReachableInv ar s0 where
  toStepInv := stepInv
  antichain := by simp [s0, toPos_root]

/-! ## 1. Non-vacuity -/

/-- Position specs apply to concrete bounded positions and goals. -/
example : ∃ b, merc_sabre.set_automaton.match_goal.MatchGoal.pos_comparable root root = ok b ∧
    (b = true ↔ Position.Comparable (toPos root) (toPos root)) :=
  MercVerified.Sabre.Proofs.pos_comparable_spec root root stepInv.bounded.1 stepInv.bounded.1

example : ∃ n, merc_sabre.set_automaton.match_goal.MatchGoal.common_prefix_length
      (Slice.from [] (by simp)) (Slice.from [] (by simp)) = ok n ∧
    n.val = (Position.lcp [] []).length := by
  obtain ⟨n, h1, h2⟩ := MercVerified.Sabre.Proofs.common_prefix_length_spec
    (Slice.from [] (by simp)) (Slice.from [] (by simp))
  exact ⟨n, h1, by simpa using h2⟩

example : ∃ p, merc_sabre.set_automaton.match_goal.MatchGoal.greatest_common_prefix
      s0.match_goals.slice = ok p ∧
    toPos p = Position.gcp (goalPositions s0.match_goals.val) :=
  MercVerified.Sabre.Proofs.greatest_common_prefix_spec s0.match_goals.slice
    (by show s0.match_goals.val ≠ []; simp [s0]) stepInv.bounded.2

example : ∃ goals', merc_sabre.set_automaton.match_goal.MatchGoal.remove_prefix
      s0.match_goals 0#usize = ok goals' ∧
    goals'.val.map (fun g => (g.announcement.rule, g.announcement.symbols_seen,
        toPos g.announcement.position, g.obligations.val.map fun mo => (mo.pattern, toPos mo.position))) =
      s0.match_goals.val.map (fun g => (g.announcement.rule, g.announcement.symbols_seen,
        (toPos g.announcement.position).drop 0,
        g.obligations.val.map fun mo => (mo.pattern, (toPos mo.position).drop 0))) :=
  MercVerified.Sabre.Proofs.remove_prefix_spec s0.match_goals 0#usize stepInv.bounded.2 (by simp)

/-- `ComputeDerivativeSpec` applies to `s0`, reading `f`. -/
example : ∃ d, merc_sabre.set_automaton.automaton.State.compute_derivative s0 f 1#usize = ok d ∧
    absGoals (d.unchanged.val ++ d.reduced.val) =
      deriv ar ∅ (absGoals s0.match_goals.val) (toPos s0.label) f ∧
    (absGoals d.completed.val).image Goal.announcement =
      eta ar (absGoals s0.match_goals.val) (toPos s0.label) f :=
  MercVerified.Sabre.Proofs.compute_derivative_spec ar s0 f 1#usize stepInv small (by simp [ar])

/-- `DeriveTransitionSpec` applies to the initial state of `f(a) → a`, reading `f`. -/
example : ∃ outputs destinations,
    merc_sabre.set_automaton.automaton.State.derive_transition s0 f 1#usize rules false =
      ok (outputs, destinations) ∧
    (outputs.val.map absAnn).toFinset = eta ar (absGoals s0.match_goals.val) (toPos s0.label) f ∧
    (destinations.val.map (absDest (patterns rules.val))).toFinset =
      deltaBy (MercDepends ar (patterns rules.val)) ar (patterns rules.val)
        (absGoals s0.match_goals.val) (toPos s0.label) f ∧
    (destinations.val.map (toPos ·.1)).Nodup :=
  MercVerified.Sabre.Proofs.derive_transition_spec ar s0 f 1#usize rules stepInv small
    transitionSmall (by simp [ar]) (by simp [rules]) rules_ok

/-- `DeriveTransitionRulesSpec` applies to `s0`, reading `f`. -/
example : ∃ outputs destinations,
    merc_sabre.set_automaton.automaton.State.derive_transition s0 f 1#usize rules false =
      ok (outputs, destinations) ∧
    (outputs.val.map fun a => (a.rule, toPos a.position)).toFinset =
      ((s0.match_goals.val.filter fun g =>
          decide ((absGoal g).obligations = {⟨shallow ar f, toPos s0.label⟩})).map
        fun g => (g.announcement.rule, toPos g.announcement.position)).toFinset ∧
    (∀ d ∈ destinations.val, ∀ gs, d.2 = .Goals gs → ∀ g ∈ gs.val,
      (g.announcement.rule ∈ rules.val ∧ ∃ i, 1 ≤ i ∧ i ≤ 1 ∧
        toPos d.1 ++ toPos g.announcement.position = toPos s0.label ++ [i] ∧
        g.obligations.val.map (fun mo => (mo.pattern, toPos mo.position)) =
          [(g.announcement.rule.lhs, toPos g.announcement.position)]) ∨
      ∃ g0 ∈ s0.match_goals.val, GoalStep ar s0 f (toPos d.1) g0 g) ∧
    (∀ g0 ∈ s0.match_goals.val,
      (toPos s0.label ∉ pos (absGoal g0).obligations ∨
        ((∃ a ∈ (absGoal g0).obligations, a.pos = toPos s0.label ∧ a.pat.hd = some f) ∧
          reduce ar (absGoal g0).obligations f (toPos s0.label) ≠ ∅)) →
      ∃ d ∈ destinations.val, ∃ gs, d.2 = .Goals gs ∧
        ∃ g ∈ gs.val, GoalStep ar s0 f (toPos d.1) g0 g) ∧
    ∀ i, 1 ≤ i → i ≤ 1 →
      (∃ d ∈ destinations.val, d.2 = .InitialState ∧ toPos d.1 = toPos s0.label ++ [i]) ∨
      ∃ d ∈ destinations.val, ∃ gs, d.2 = .Goals gs ∧ ∀ r ∈ rules.val, ∃ g ∈ gs.val,
        g.announcement.rule = r ∧
        toPos d.1 ++ toPos g.announcement.position = toPos s0.label ++ [i] ∧
        g.obligations.val.map (fun mo => (mo.pattern, toPos mo.position)) =
          [(r.lhs, toPos g.announcement.position)] :=
  MercVerified.Sabre.Proofs.derive_transition_rules_spec ar s0 f 1#usize rules stepInv small
    transitionSmall (by simp [ar]) (by simp [rules]) rules_ok

/-- `DeriveTransitionPreservesInvSpec` applies to `s0`, reading `f`. -/
example : ∃ outputs destinations,
    merc_sabre.set_automaton.automaton.State.derive_transition s0 f 1#usize rules false =
      ok (outputs, destinations) ∧
    ∀ d ∈ destinations.val, ∀ gs, d.2 = .Goals gs →
      ∃ s', merc_sabre.set_automaton.automaton.State.new gs = ok s' ∧
        s'.match_goals = gs ∧ ReachableInv ar s' :=
  MercVerified.Sabre.Proofs.derive_transition_preserves_inv_spec ar s0 f 1#usize rules reachableInv
    small transitionSmall (by simp [ar]) (by simp [rules]) rules_ok

/-- `f(a)` is not yet matched when reading `f`: the theory's output is empty (the goal's only
obligation `f(a)` is not `f(ω)`). -/
example : eta ar (absGoals s0.match_goals.val) (toPos s0.label) f = ∅ := by
  simp [eta, absGoals, absGoal, absObl, s0, lhs_toPat, toPos_root, shallow, ar]

/-- Non-empty `eta` and `arity = 0`: the rule `a → a` matches immediately when reading `a`. -/
def ruleA : Rule :=
  { conditions := alloc.vec.Vec.from [] (by simp), lhs := .sym a, rhs := .sym a }

def sA : SAState where
  label := root
  match_goals := alloc.vec.Vec.from
    [{ obligations := alloc.vec.Vec.from [{ pattern := ruleA.lhs, position := root }] (by simp; scalar_tac)
       announcement := { rule := ruleA, position := root, symbols_seen := 0#usize } }]
    (by simp; scalar_tac)

example : eta ar (absGoals sA.match_goals.val) (toPos sA.label) a = {⟨.app a [], []⟩} := by
  simp [eta, absGoals, absGoal, absObl, absAnn, sA, ruleA, toPat, toPos_root, shallow, ar, a, f,
    Finset.filter_singleton]

/-! ## 2. `Dom` is needed -/

/-- A binder: `λx:S. x`. -/
def lam : DataExpression := .binder .lambda [("x", "S")] (.var "x" "S")

example : ¬ Dom lam := by simp [lam, Dom]

/-- `toPat` reads a binder as `ω`, but merc's `is_data_variable` says it is not a variable. -/
example : toPat lam = .omega ∧
    merc_data.data_terms.is_data_variable
      merc_data.data_expression.inner.DataExpression.Insts.Merc_atermAtermTerm lam = ok false := by
  refine ⟨by simp [lam, toPat], ?_⟩
  rw [merc_data.data_terms.is_data_variable_spec]
  rfl

/-- merc's `data_function_symbol` panics on a binder. -/
example : merc_data.data_expression.inner.DataExpression.data_function_symbol lam = fail .panic := by
  rw [merc_data.data_expression.inner.DataExpression.data_function_symbol_spec]
  rfl

/-- So no reading of merc's expressions as patterns satisfies both former `TermModel` fields on a
binder: `is_variable` forces `toPat lam ≠ ω`, and then `head` forces `data_function_symbol lam` to
succeed. -/
example (P : DataExpression → Pat DataFunctionSymbol)
    (is_variable : ∀ e, merc_data.data_terms.is_data_variable
      merc_data.data_expression.inner.DataExpression.Insts.Merc_atermAtermTerm e =
        ok (decide (P e = .omega)))
    (head : ∀ e g args, P e = .app g args →
      ∃ r, merc_data.data_expression.inner.DataExpression.data_function_symbol e = ok r) :
    False := by
  have h1 := is_variable lam
  rw [merc_data.data_terms.is_data_variable_spec] at h1
  have h2 : P lam ≠ .omega := by
    intro h
    rw [h] at h1
    exact absurd (Result.ok_injective h1) (by decide)
  cases hP : P lam with
  | omega => exact h2 hP
  | app g args =>
    obtain ⟨r, hr⟩ := head lam g args hP
    rw [merc_data.data_expression.inner.DataExpression.data_function_symbol_spec] at hr
    exact absurd hr (by simp [lam])

/-! ## 3. Hypothesis necessity counterexamples -/

/-- Dropping `∀ p ∈ goalPositions goals.val, n.val ≤ p.length` breaks `RemovePrefixSpec`:
slicing past `root` (`length = 0`) with `n = 1` fails instead of returning `ok`. -/
example : merc_sabre.set_automaton.match_goal.MatchGoal.remove_prefix s0.match_goals 1#usize =
    fail .undef := by
  obtain ⟨s, hs, hsv⟩ := MercVerified.Sabre.Proofs.indices_ok root stepInv.bounded.1
  have hsl : s.val.length = 0 := by rw [hsv]; rfl
  generalize h1 : (1#usize : Std.Usize) = n
  have hnv : n.val = 1 := by rw [← h1]; rfl
  have hdef : merc_sabre.set_automaton.match_goal.MatchGoal.remove_prefix s0.match_goals n =
      (do
        let back ← merc_sabre.set_automaton.match_goal.MatchGoal.remove_prefix_loop0
          { slice := s0.match_goals.slice } (fun im => im) n
        ok ({ slice := back.slice } : alloc.vec.Vec MatchGoal)) := by
    unfold merc_sabre.set_automaton.match_goal.MatchGoal.remove_prefix
    simp only [Std.lift, Std.bind_ok, alloc.vec.Vec.deref_mut, core.slice.Slice.iter_mut]
    rfl
  rw [hdef]
  unfold merc_sabre.set_automaton.match_goal.MatchGoal.remove_prefix_loop0
  have hbody : merc_sabre.set_automaton.match_goal.MatchGoal.remove_prefix_loop0.body n
      { slice := s0.match_goals.slice } (fun im => im) = fail .undef := by
    have hlen : (s0.match_goals.slice).val.length = 1 := rfl
    unfold merc_sabre.set_automaton.match_goal.MatchGoal.remove_prefix_loop0.body
    simp [core.slice.iter.IteratorIterMut.next, hlen,
      Slice.index_SliceIndexRangeFromUsizeSliceInst,
      core.slice.index.SliceIndexRangeFromUsizeSlice.index, Slice.length, hnv]
    erw [hs]
    simp only [Std.bind_ok, hsl, Nat.not_le.2 Nat.zero_lt_one, ↓reduceIte, Std.bind_fail]
  rw [Aeneas.Std.loop.eq_1]
  simp only [hbody, Std.bind_fail]

/-- Dropping `StepInv.distinct.1` (`Nodup` obligation positions) breaks `ComputeDerivativeSpec`:
a goal with two duplicate obligations `[a@[], a@[]]` is announced by `eta` (`toFinset` collapses
the duplicate to `{a@[]}`), while merc's `classify_match_goal` checks `obligations.len() == 1`,
classifies the goal as `Reducible`, and returns `completed = []`. -/
def dupGoal : MatchGoal where
  obligations := alloc.vec.Vec.from
    [{ pattern := .sym a, position := root }, { pattern := .sym a, position := root }]
    (by simp; scalar_tac)
  announcement := { rule := ruleA, position := root, symbols_seen := 0#usize }

example : eta ar (absGoals [dupGoal]) (toPos root) a = {⟨.app a [], []⟩} ∧
    merc_sabre.set_automaton.automaton.State.classify_match_goal dupGoal a root =
      ok .Reducible := by
  refine ⟨by simp [eta, absGoals, absGoal, absObl, absAnn, dupGoal, ruleA, toPat, toPos_root,
      shallow, ar, a, f, Finset.filter_singleton], ?_⟩
  rw [MercVerified.Sabre.Proofs.classify_ok dupGoal a root
    (by simp [dupGoal, toPat]) (by simp [dupGoal, Dom])]
  simp [MercVerified.Sabre.Proofs.Cls, dupGoal, toPos_root, toPat, Pat.hd]

/-- Dropping `rules.val ≠ []` breaks `DeriveTransitionSpec`: with `rules = []`, the theory has no
fresh goals at `[1]`, so `deltaBy` of `{a@[] ↪ a@[]}` reading `f` (`arity = 1`) is empty, while
merc emits `InitialState` at `[1]`. -/
example : deltaBy (MercDepends ar (patterns [])) ar (patterns [])
      (absGoals sA.match_goals.val) (toPos sA.label) f = ∅ := by
  simp [deltaBy, classesBy, deriv, patterns, sA, absGoals, absGoal, absObl,
    ruleA, toPat, toPos_root, pos, Pat.hd, a, f]

end MercVerifiedTest.SetAutomatonStep
