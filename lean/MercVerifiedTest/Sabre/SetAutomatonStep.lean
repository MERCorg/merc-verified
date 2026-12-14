import MercVerified.Sabre.Proofs.Transition_Proofs

/-!
# Tests for `MercVerified.Sabre.SetAutomatonStep`

1. **Non-vacuity.** The hypotheses of `DeriveTransitionSpec` and `DeriveTransitionRulesSpec` hold
   together on a concrete merc state: the initial state of the rule `f(a) → a`, in the models of
   merc's terms and positions (`MercVerified/Code/`). So the theorems say something about that
   state.
2. **`Dom` is needed.** On a binder, merc's `is_data_variable` is `false` while `toPat` reads it as
   `ω`, and `data_function_symbol` panics. The former `TermModel` hypothesis required
   `is_data_variable e = (toPat e = ω)` for *every* `e`, together with `data_function_symbol`
   succeeding on every `toPat e = f(…)`; no reading of merc's expressions with binders can satisfy
   both, so the statements now assume `Dom` instead.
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

/-! ## 1. Non-vacuity -/

/-- `DeriveTransitionSpec` applies to the initial state of `f(a) → a`, reading `f`. -/
example : ∃ outputs destinations,
    merc_sabre.set_automaton.automaton.State.derive_transition s0 f 1#usize rules false =
      ok (outputs, destinations) ∧
    (outputs.val.map absAnn).toFinset = eta ar (absGoals s0.match_goals.val) (toPos s0.label) f ∧
    (destinations.val.map (absDest (patterns rules.val))).toFinset =
      deltaBy (MercDepends ar (patterns rules.val)) ar (patterns rules.val)
        (absGoals s0.match_goals.val) (toPos s0.label) f :=
  MercVerified.Sabre.Proofs.derive_transition_spec ar s0 f 1#usize rules stepInv small
    transitionSmall (by simp [ar]) (by simp [rules]) rules_ok

/-- `DeriveTransitionRulesSpec` applies to the same state. -/
example : DeriveTransitionRulesSpec ar := MercVerified.Sabre.Proofs.derive_transition_rules_spec ar

/-- `f(a)` is not yet matched when reading `f`: the theory's output is empty (the goal's only
obligation `f(a)` is not `f(ω)`). -/
example : eta ar (absGoals s0.match_goals.val) (toPos s0.label) f = ∅ := by
  simp [eta, absGoals, absGoal, absObl, s0, lhs_toPat, toPos_root, shallow, ar]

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

end MercVerifiedTest.SetAutomatonStep
