module

public import MercVerified.Sabre.SetAutomatonStep
public import Aeneas.Std.WP

@[expose] public section

noncomputable section

/-!
# merc's terms as patterns

The facts about merc's term functions that the proofs of the set automaton step use, proved from
the models in `MercVerified/Code/` (they were the fields of the former `TermModel` hypothesis).
Only `is_variable` and `toPat_arguments` need `Dom`: on the other kinds of expressions `toPat` is
`ω` while merc's `is_data_variable` is `false`.

Machine-generated; may be freely edited or regenerated (see AGENTS.md).
-/

open Aeneas Aeneas.Std Result
open MercLib.SetAutomaton
open verified
open MercVerified.Sabre

namespace MercVerified.Sabre.Proofs

/-- The function symbols of the theory, in the proofs: merc's function symbols. -/
abbrev F := DataFunctionSymbol

theorem toPatArgs_eq : ∀ l : List DataExpression, toPatArgs l = l.map toPat
  | [] => by simp [toPatArgs]
  | a :: l => by simp [toPatArgs, toPatArgs_eq l]

theorem domArgs_iff : ∀ l : List DataExpression, DomArgs l ↔ ∀ a ∈ l, Dom a
  | [] => by simp [DomArgs]
  | a :: l => by simp [DomArgs, domArgs_iff l]

theorem toPat_app (e : DataExpression) (h : toPat e ≠ .omega) :
    ∃ f args, toPat e = .app f args := by
  cases hh : toPat e with
  | omega => exact absurd hh h
  | app f args => exact ⟨f, args, rfl⟩

/-- `is_data_variable` holds exactly on the expressions read as `ω`, in `Dom`. -/
theorem is_variable (e : DataExpression) (hD : Dom e) :
    merc_data.data_terms.is_data_variable
      merc_data.data_expression.inner.DataExpression.Insts.Merc_atermAtermTerm e =
    ok (decide (toPat e = .omega)) := by
  rw [merc_data.data_terms.is_data_variable_spec]
  cases e with
  | var => rfl
  | sym f => rfl
  | app h args =>
    cases h <;> simp_all [Dom, toPat]
  | _ => simp [Dom] at hD

/-- The head symbol of an application or constant. -/
theorem toPat_head (e : DataExpression) (f : DataFunctionSymbol) (args : List (Pat F))
    (h : toPat e = .app f args) :
    ∃ r, merc_data.data_expression.inner.DataExpression.data_function_symbol e = ok r ∧ r = f := by
  cases e with
  | sym g =>
    simp only [toPat, Pat.app.injEq] at h
    exact ⟨g, merc_data.data_expression.inner.DataExpression.data_function_symbol_sym g, h.1⟩
  | app hd xs =>
    cases hd with
    | sym g =>
      simp only [toPat, Pat.app.injEq] at h
      exact ⟨g, merc_data.data_expression.inner.DataExpression.data_function_symbol_app g xs, h.1⟩
    | _ => simp [toPat] at h
  | _ => simp [toPat] at h

/-- `DataFunctionSymbol::copy` borrows the same symbol. -/
theorem copy_sym (g : DataFunctionSymbol) :
    ∃ r, merc_data.data_expression.inner.DataFunctionSymbol.copy g = ok r ∧ r = g :=
  ⟨g, merc_data.data_expression.inner.DataFunctionSymbol.copy_spec g, rfl⟩

/-- Symbols are compared by identity. -/
theorem sym_eq (r r' : DataFunctionSymbolRef) :
    merc_data.data_expression.inner.DataFunctionSymbolRef.Insts.CoreCmpPartialEqDataFunctionSymbolRef.eq
      r r' = ok (decide (r = r')) :=
  merc_data.data_expression.inner.DataFunctionSymbolRef.eq_spec r r'

/-- The arguments of an application in `Dom`, in order, and in `Dom`. -/
theorem toPat_arguments (e : DataExpression) (f : DataFunctionSymbol) (args : List (Pat F))
    (hD : Dom e) (h : toPat e = .app f args) :
    ∃ v, merc_sabre.set_automaton.automaton.data_arguments_vec e = ok v ∧
      v.val.map toPat = args ∧ ∀ a ∈ v.val, Dom a := by
  cases e with
  | sym g =>
    simp only [toPat, Pat.app.injEq] at h
    exact ⟨_, merc_sabre.set_automaton.automaton.data_arguments_vec_sym g, by simp [h.2], by simp⟩
  | app hd xs =>
    cases hd with
    | sym g =>
      simp only [toPat, Pat.app.injEq] at h
      simp only [Dom] at hD
      refine ⟨_, merc_sabre.set_automaton.automaton.data_arguments_vec_app _ xs hD.1, ?_, ?_⟩
      · simp [← h.2, toPatArgs_eq]
      · simpa using (domArgs_iff xs).1 hD.2
    | _ => simp [toPat] at h
  | _ => simp [toPat] at h

/-- `clone` gives the same term. -/
theorem toPat_clone (e : DataExpression) :
    ∃ e', merc_data.data_expression.inner.DataExpression.Insts.CoreCloneClone.clone e = ok e' ∧
      toPat e' = toPat e :=
  ⟨e, merc_data.data_expression.inner.DataExpression.clone_spec e, rfl⟩

/-- `Rule::clone` gives the same rule. -/
theorem rule_clone (r : Rule) :
    ∃ r', merc_sabre.rewrite_specification.Rule.Insts.CoreCloneClone.clone r = ok r' ∧
      toPat r'.lhs = toPat r.lhs :=
  ⟨r, merc_sabre.rewrite_specification.Rule.clone_spec r, rfl⟩

/-- merc's equality of terms never fails. -/
theorem expr_eq (a b : DataExpression) : ∃ r,
    merc_data.data_expression.inner.DataExpression.Insts.CoreCmpPartialEqDataExpression.eq a b =
      ok r :=
  ⟨_, merc_data.data_expression.inner.DataExpression.eq_spec a b⟩

/-- merc's order on terms never fails and is a total preorder. -/
theorem expr_cmp : ∃ c, (∀ a b, merc_data.data_expression.inner.DataExpression.Insts.CoreCmpOrd.cmp a b =
    ok (c a b)) ∧ Ordering.IsTotalPreorder c :=
  ⟨_, merc_data.data_expression.inner.DataExpression.cmp_spec,
    @MercVerified.Model.isTotalPreorder_of_transCmp _ _ MercVerified.Model.exprCmp_transCmp⟩

/-- The derived order on rules never fails and is a total preorder. -/
theorem rule_cmp : ∃ c, (∀ a b, merc_sabre.rewrite_specification.Rule.Insts.CoreCmpOrd.cmp a b =
    ok (c a b)) ∧ Ordering.IsTotalPreorder c :=
  ⟨_, merc_sabre.rewrite_specification.Rule.cmp_spec,
    @MercVerified.Model.isTotalPreorder_of_transCmp _ _ MercVerified.Model.ruleCmp_transCmp⟩

end MercVerified.Sabre.Proofs

end
