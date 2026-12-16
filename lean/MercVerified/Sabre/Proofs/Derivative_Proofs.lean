module

public import MercVerified.Sabre.Proofs.Basic_Proofs
public import MercVerified.Sabre.Proofs.Term_Proofs
public import MercVerified.Sabre.Proofs.IterMut_Proofs
public import Aeneas.Std.WP
import all MercVerified.Sabre.Proofs.Basic_Proofs
import all Aeneas.Std.Alloc.Vec
import all Aeneas.Std.Slice
import all Aeneas.Std.Core.Cmp
import all Aeneas.Std.Scalar.Ops.Add
import all Aeneas.Std.Array.Core
import all MercVerified.Code.Funs

@[expose] public section

noncomputable section

/-!
# The derivative of a state: `compute_derivative`

Towards `ComputeDerivativeSpec` of `MercVerified.Sabre.SetAutomatonStep`: the classification of
a match goal (`classify_match_goal`), the reduction of its obligations (`reduce_obligations`) and
the loop of `compute_derivative`.

Machine-generated; may be freely edited or regenerated (see AGENTS.md).
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open MercLib.SetAutomaton
open verified
open MercVerified.Sabre

namespace MercVerified.Sabre.Proofs

/-! ### `Result` and machine-integer helpers -/

theorem eq_ok_of_spec {α : Type} {m : Result α} {v : α} (h : WP.spec m (· = v)) : m = ok v := by
  obtain ⟨w, hw, rfl⟩ := exists_ok_of_spec h
  exact hw

theorem vec_index_ok {α : Type} (v : alloc.vec.Vec α) (i : Std.Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok (v.val[i.val]) := by
  rw [alloc.vec.Vec.index_slice_index]
  exact eq_ok_of_spec (alloc.vec.Vec.index_usize_spec v i h)

theorem usize_succ_ok (i : Std.Usize) (h : i.val < Std.Usize.max) :
    ∃ j : Std.Usize, i + 1#usize = ok j ∧ j.val = i.val + 1 := by
  obtain ⟨j, hj, hv⟩ := exists_ok_of_spec (UScalar.add_spec (x := i) (y := 1#usize)
    (by scalar_tac))
  exact ⟨j, hj, by simpa using hv⟩

theorem vec_len_lt {α : Type} (v : alloc.vec.Vec α) (i : Std.Usize) :
    (i < alloc.vec.Vec.len v) ↔ i.val < v.val.length := by
  rw [UScalar.lt_equiv]; simp

theorem exists_take_succ {α : Type} (l : List α) (i : ℕ) (h : i < l.length) (P : α → Prop) :
    (∃ x ∈ l.take (i + 1), P x) ↔ (∃ x ∈ l.take i, P x) ∨ P l[i] := by
  simp only [List.take_succ_eq_append_getElem h, List.mem_append, List.mem_singleton, or_and_right,
    exists_or, exists_eq_left]

theorem forall_take_succ {α : Type} (l : List α) (i : ℕ) (h : i < l.length) (P : α → Prop) :
    (∀ x ∈ l.take (i + 1), P x) ↔ (∀ x ∈ l.take i, P x) ∧ P l[i] := by
  simp only [List.take_succ_eq_append_getElem h, List.mem_append, List.mem_singleton, or_imp,
    forall_and, forall_eq]


/-! ### The invariant, per obligation -/

theorem _root_.MercVerified.Sabre.StepInv.obl {ar : F → ℕ} {s : SAState} (h : StepInv ar s)
    {g : MatchGoal} (hg : g ∈ s.match_goals.val) :
    ∀ mo ∈ g.obligations.val, toPat mo.pattern ≠ .omega ∧ (toPat mo.pattern).WF ar :=
  fun mo hmo => ((h.wf g hg).2 mo hmo).2

theorem _root_.MercVerified.Sabre.StepInv.oblDom {ar : F → ℕ} {s : SAState} (h : StepInv ar s)
    {g : MatchGoal} (hg : g ∈ s.match_goals.val) :
    ∀ mo ∈ g.obligations.val, Dom mo.pattern :=
  fun mo hmo => ((h.wf g hg).2 mo hmo).1

/-! ### Symbols -/

/-- `has_head` compares the head symbol of the pattern with `symbol`. -/
theorem has_head_ok (mo : MatchObligation) (symbol : DataFunctionSymbol)
    (hne : toPat mo.pattern ≠ .omega) :
    merc_sabre.set_automaton.automaton.State.has_head mo symbol =
      ok (decide ((toPat mo.pattern).hd = some (symbol))) := by
  obtain ⟨f, args, hf⟩ := toPat_app _ hne
  obtain ⟨r, hr, hrf⟩ := toPat_head _ f args hf
  obtain ⟨r', hr', hr'f⟩ := copy_sym symbol
  simp only [merc_sabre.set_automaton.automaton.State.has_head, hr, hr', Std.bind_ok, sym_eq,
    hrf, hr'f, hf, Pat.hd, Option.some.injEq]

/-- `is_reduced`: the head is `symbol` and the obligation is at the label. -/
theorem is_reduced_ok (mo : MatchObligation) (symbol : DataFunctionSymbol)
    (label : DataPosition) (hne : toPat mo.pattern ≠ .omega) :
    merc_sabre.set_automaton.automaton.State.is_reduced mo symbol label =
      ok (decide ((toPat mo.pattern).hd = some (symbol) ∧
        toPos mo.position = toPos label)) := by
  obtain ⟨f, args, hf⟩ := toPat_app _ hne
  obtain ⟨r, hr, hrf⟩ := toPat_head _ f args hf
  obtain ⟨r', hr', hr'f⟩ := copy_sym symbol
  simp only [merc_sabre.set_automaton.automaton.State.is_reduced, hr, hr', Std.bind_ok, sym_eq,
    hrf, hr'f, hf, Pat.hd, Option.some.injEq, pos_eq_ok]
  by_cases e : f = symbol <;> simp [e]

/-! ### `classify_match_goal` -/

/-- The loop `all_variables`: every argument is a variable. -/
theorem allvars_ok (args : alloc.vec.Vec DataExpression) (hD : ∀ a ∈ args.val, Dom a) :
    merc_sabre.set_automaton.automaton.State.classify_match_goal_loop0 args true 0#usize =
      ok (decide (∀ a ∈ args.val, toPat a = .omega)) := by
  apply eq_ok_of_spec
  unfold merc_sabre.set_automaton.automaton.State.classify_match_goal_loop0
  apply loop.spec_decr_nat (fun (p : Bool × Std.Usize) => args.val.length - p.2.val)
    (fun p => p.2.val ≤ args.val.length ∧
      p.1 = decide (∀ a ∈ args.val.take p.2.val, toPat a = .omega))
  · rintro ⟨b, i⟩ ⟨hi, hb⟩
    dsimp only at hi hb
    unfold merc_sabre.set_automaton.automaton.State.classify_match_goal_loop0.body
    by_cases h : i.val < args.val.length
    · obtain ⟨j, hj, hjv⟩ := usize_succ_ok i (by have := args.property; scalar_tac)
      by_cases e : toPat args.val[i.val] = .omega
      · simp only [(vec_len_lt args i).2 h, ite_true, vec_index_ok args i h, Std.bind_ok,
          is_variable _ (hD _ (List.getElem_mem h)), hj, e, decide_true, WP.spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        simp only [hjv, forall_take_succ _ _ h, hb]
        simp [e]
      · simp only [(vec_len_lt args i).2 h, ite_true, vec_index_ok args i h, Std.bind_ok,
          is_variable _ (hD _ (List.getElem_mem h)), hj, e, decide_false, Bool.false_eq_true, ite_false, WP.spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        simp only [hjv, forall_take_succ _ _ h]
        simp [e]
    · have h' : ¬ i < alloc.vec.Vec.len args := fun h'' => h ((vec_len_lt args i).1 h'')
      simp only [h', ite_false, WP.spec_ok]
      have : i.val = args.val.length := by omega
      rw [hb, this, List.take_length]
  · exact ⟨by simp, by simp⟩

/-- What the three scan loops of `classify_match_goal` compute, after `o` obligations: whether
an obligation at the label has another head symbol, and whether one is at the label. -/
def ScanInv (os : List MatchObligation) (f : F) (l : Position) (p : Bool × Bool × Std.Usize) :
    Prop :=
  p.2.2.val ≤ os.length ∧
  p.1 = decide (∃ mo ∈ os.take p.2.2.val, toPos mo.position = l ∧ (toPat mo.pattern).hd ≠ some f) ∧
  p.2.1 = decide (∃ mo ∈ os.take p.2.2.val, toPos mo.position = l)

/-- The body of the scan loops, which Aeneas generates three times. -/
def scanBody (v : alloc.vec.Vec MatchObligation) (symbol : DataFunctionSymbol)
    (label : DataPosition) (discarded at_label : Bool) (o : Std.Usize) :
    Result (ControlFlow (Bool × Bool × Std.Usize) (Bool × Bool)) := do
  let i := alloc.vec.Vec.len v
  if o < i
  then
    let mo ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        merc_sabre.set_automaton.automaton.MatchObligation) v o
    let b ←
      merc_sabre.utilities.data_position.DataPosition.Insts.CoreCmpPartialEqDataPosition.eq
        mo.position label
    let r ←
      if b
      then
        do
        let b1 ← merc_sabre.set_automaton.automaton.State.has_head mo symbol
        let b2 ← if b1
                   then ok discarded
                   else ok true
        ok (b2, true)
      else ok (discarded, at_label)
    let o1 ← o + 1#usize
    ok (cont (r.1, r.2, o1))
  else ok (done (discarded, at_label))

theorem scan_spec (v : alloc.vec.Vec MatchObligation) (symbol : DataFunctionSymbol)
    (label : DataPosition) (hwf : ∀ mo ∈ v.val, toPat mo.pattern ≠ .omega) :
    loop (fun (p : Bool × Bool × Std.Usize) => scanBody v symbol label p.1 p.2.1 p.2.2)
      (false, false, 0#usize) ⦃ r =>
        r = (decide (∃ mo ∈ v.val, toPos mo.position = toPos label ∧
              (toPat mo.pattern).hd ≠ some (symbol)),
            decide (∃ mo ∈ v.val, toPos mo.position = toPos label)) ⦄ := by
  apply loop.spec_decr_nat (fun (p : Bool × Bool × Std.Usize) => v.val.length - p.2.2.val)
    (ScanInv v.val (symbol) (toPos label))
  · rintro ⟨d, a, o⟩ ⟨ho, hd, ha⟩
    dsimp only at ho hd ha
    unfold scanBody
    by_cases h : o.val < v.val.length
    · obtain ⟨j, hj, hjv⟩ := usize_succ_ok o (by have := v.property; scalar_tac)
      have hmo := hwf _ (List.getElem_mem h)
      by_cases e1 : toPos v.val[o.val].position = toPos label
      · by_cases e2 : (toPat v.val[o.val].pattern).hd = some (symbol)
        · simp only [(vec_len_lt v o).2 h, ite_true, vec_index_ok v o h, Std.bind_ok, pos_eq_ok,
            has_head_ok _ symbol hmo, hj, e1, e2, decide_true, WP.spec_ok]
          refine ⟨⟨by dsimp only; omega, ?_, ?_⟩, by omega⟩
          · simp only [hjv, exists_take_succ _ _ h]; simp [e1, e2, hd]
          · simp only [hjv, exists_take_succ _ _ h]; simp [e1]
        · simp only [(vec_len_lt v o).2 h, ite_true, vec_index_ok v o h, Std.bind_ok, pos_eq_ok,
            has_head_ok _ symbol hmo, hj, e1, e2, decide_true, decide_false, Bool.false_eq_true,
            ite_false, WP.spec_ok]
          refine ⟨⟨by dsimp only; omega, ?_, ?_⟩, by omega⟩
          · simp only [hjv, exists_take_succ _ _ h]; simp [e1, e2]
          · simp only [hjv, exists_take_succ _ _ h]; simp [e1]
      · simp only [(vec_len_lt v o).2 h, ite_true, vec_index_ok v o h, Std.bind_ok, pos_eq_ok,
          hj, e1, decide_false, Bool.false_eq_true, ite_false, WP.spec_ok]
        refine ⟨⟨by dsimp only; omega, ?_, ?_⟩, by omega⟩
        · simp only [hjv, exists_take_succ _ _ h]; simp [e1, hd]
        · simp only [hjv, exists_take_succ _ _ h]; simp [e1, ha]
    · have h' : ¬ o < alloc.vec.Vec.len v := fun h'' => h ((vec_len_lt v o).1 h'')
      simp only [h', ite_false, WP.spec_ok]
      have : o.val = v.val.length := by omega
      rw [hd, ha, this, List.take_length]
  · exact ⟨by simp, by simp, by simp⟩

open Classical in
/-- The classification of a goal, read on its obligations: completed (a single obligation, at
the label, of the form `f(ω, …, ω)`), discarded (an obligation at the label with another head),
reducible (an obligation at the label) or unchanged. -/
def Cls (f : F) (l : Position) (g : MatchGoal) :
    merc_sabre.set_automaton.automaton.MatchGoalClassification :=
  if ∃ mo, g.obligations.val = [mo] ∧ toPos mo.position = l ∧
      ∃ args, toPat mo.pattern = .app f args ∧ ∀ a ∈ args, a = .omega then .Completed
  else if ∃ mo ∈ g.obligations.val, toPos mo.position = l ∧ (toPat mo.pattern).hd ≠ some f then
    .Discarded
  else if ∃ mo ∈ g.obligations.val, toPos mo.position = l then .Reducible
  else .Unchanged

theorem scan_loop1_ok (v : alloc.vec.Vec MatchObligation) (symbol : DataFunctionSymbol)
    (label : DataPosition) (hwf : ∀ mo ∈ v.val, toPat mo.pattern ≠ .omega) :
    merc_sabre.set_automaton.automaton.State.classify_match_goal_loop1 v symbol label false false
      0#usize = ok (decide (∃ mo ∈ v.val, toPos mo.position = toPos label ∧
              (toPat mo.pattern).hd ≠ some (symbol)),
            decide (∃ mo ∈ v.val, toPos mo.position = toPos label)) := by
  unfold merc_sabre.set_automaton.automaton.State.classify_match_goal_loop1
  have : (fun (x : Bool × Bool × Std.Usize) => match x with
      | (d, a, o) => merc_sabre.set_automaton.automaton.State.classify_match_goal_loop1.body v
          symbol label d a o) = fun p => scanBody v symbol label p.1 p.2.1 p.2.2 := by
    funext ⟨d, a, o⟩
    unfold merc_sabre.set_automaton.automaton.State.classify_match_goal_loop1.body scanBody
    rfl
  rw [this]
  exact eq_ok_of_spec (scan_spec v symbol label hwf)

theorem scan_loop2_ok (v : alloc.vec.Vec MatchObligation) (symbol : DataFunctionSymbol)
    (label : DataPosition) (hwf : ∀ mo ∈ v.val, toPat mo.pattern ≠ .omega) :
    merc_sabre.set_automaton.automaton.State.classify_match_goal_loop2 v symbol label false false
      0#usize = ok (decide (∃ mo ∈ v.val, toPos mo.position = toPos label ∧
              (toPat mo.pattern).hd ≠ some (symbol)),
            decide (∃ mo ∈ v.val, toPos mo.position = toPos label)) := by
  unfold merc_sabre.set_automaton.automaton.State.classify_match_goal_loop2
  have : (fun (x : Bool × Bool × Std.Usize) => match x with
      | (d, a, o) => merc_sabre.set_automaton.automaton.State.classify_match_goal_loop2.body v
          symbol label d a o) = fun p => scanBody v symbol label p.1 p.2.1 p.2.2 := by
    funext ⟨d, a, o⟩
    unfold merc_sabre.set_automaton.automaton.State.classify_match_goal_loop2.body scanBody
    rfl
  rw [this]
  exact eq_ok_of_spec (scan_spec v symbol label hwf)

theorem scan_loop3_ok (v : alloc.vec.Vec MatchObligation) (symbol : DataFunctionSymbol)
    (label : DataPosition) (hwf : ∀ mo ∈ v.val, toPat mo.pattern ≠ .omega) :
    merc_sabre.set_automaton.automaton.State.classify_match_goal_loop3 v symbol label false false
      0#usize = ok (decide (∃ mo ∈ v.val, toPos mo.position = toPos label ∧
              (toPat mo.pattern).hd ≠ some (symbol)),
            decide (∃ mo ∈ v.val, toPos mo.position = toPos label)) := by
  unfold merc_sabre.set_automaton.automaton.State.classify_match_goal_loop3
  have : (fun (x : Bool × Bool × Std.Usize) => match x with
      | (d, a, o) => merc_sabre.set_automaton.automaton.State.classify_match_goal_loop3.body v
          symbol label d a o) = fun p => scanBody v symbol label p.1 p.2.1 p.2.2 := by
    funext ⟨d, a, o⟩
    unfold merc_sabre.set_automaton.automaton.State.classify_match_goal_loop3.body scanBody
    rfl
  rw [this]
  exact eq_ok_of_spec (scan_spec v symbol label hwf)

theorem scan_loop4_ok (v : alloc.vec.Vec MatchObligation) (symbol : DataFunctionSymbol)
    (label : DataPosition) (hwf : ∀ mo ∈ v.val, toPat mo.pattern ≠ .omega) :
    merc_sabre.set_automaton.automaton.State.classify_match_goal_loop4 v symbol label false false
      0#usize = ok (decide (∃ mo ∈ v.val, toPos mo.position = toPos label ∧
              (toPat mo.pattern).hd ≠ some (symbol)),
            decide (∃ mo ∈ v.val, toPos mo.position = toPos label)) := by
  unfold merc_sabre.set_automaton.automaton.State.classify_match_goal_loop4
  have : (fun (x : Bool × Bool × Std.Usize) => match x with
      | (d, a, o) => merc_sabre.set_automaton.automaton.State.classify_match_goal_loop4.body v
          symbol label d a o) = fun p => scanBody v symbol label p.1 p.2.1 p.2.2 := by
    funext ⟨d, a, o⟩
    unfold merc_sabre.set_automaton.automaton.State.classify_match_goal_loop4.body scanBody
    rfl
  rw [this]
  exact eq_ok_of_spec (scan_spec v symbol label hwf)

/-- The classification of `classify_match_goal`, when no obligation is `ω`. -/
theorem classify_ok (g : MatchGoal) (symbol : DataFunctionSymbol) (label : DataPosition)
    (hwf : ∀ mo ∈ g.obligations.val, toPat mo.pattern ≠ .omega)
    (hdom : ∀ mo ∈ g.obligations.val, Dom mo.pattern) :
    merc_sabre.set_automaton.automaton.State.classify_match_goal g symbol label =
      ok (Cls (symbol) (toPos label) g) := by
  have h1 := scan_loop1_ok g.obligations symbol label hwf
  have h2 := scan_loop2_ok g.obligations symbol label hwf
  have h3 := scan_loop3_ok g.obligations symbol label hwf
  have h4 := scan_loop4_ok g.obligations symbol label hwf
  unfold merc_sabre.set_automaton.automaton.State.classify_match_goal
  by_cases hl : g.obligations.val.length = 1
  · obtain ⟨mo, hmo⟩ := List.length_eq_one_iff.mp hl
    have hlen : alloc.vec.Vec.len g.obligations = 1#usize := by
      apply UScalar.eq_of_val_eq; simp [hl]
    have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice MatchObligation)
        g.obligations 0#usize = ok mo := by
      rw [vec_index_ok _ _ (by simp [hl])]; simp [hmo]
    have hmw : toPat mo.pattern ≠ .omega := hwf mo (by simp [hmo])
    simp only [hlen, ite_true, hidx, Std.bind_ok, pos_eq_ok]
    by_cases hp : toPos mo.position = toPos label
    · simp only [hp, decide_true, ite_true, has_head_ok mo symbol hmw, Std.bind_ok]
      by_cases hh : (toPat mo.pattern).hd = some (symbol)
      · obtain ⟨f', args, hf'⟩ := toPat_app _ hmw
        have hff : f' = symbol := by simpa [hf', Pat.hd] using hh
        subst f'
        obtain ⟨av, hav, havm, havd⟩ := toPat_arguments _ _ _ (hdom mo (by simp [hmo])) hf'
        simp only [hh, decide_true, ite_true, hav, Std.bind_ok, allvars_ok av havd]
        by_cases hall : ∀ a ∈ av.val, toPat a = .omega
        · have hc : ∃ mo', g.obligations.val = [mo'] ∧ toPos mo'.position = toPos label ∧
              ∃ args, toPat mo'.pattern = .app (symbol) args ∧ ∀ a ∈ args, a = .omega :=
            ⟨mo, hmo, hp, args, hf', by
              intro a ha; rw [← havm] at ha
              obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha; exact hall b hb⟩
          have hd : decide (∀ a ∈ av.val, toPat a = .omega) = true := decide_eq_true hall
          simp only [hd, ite_true]
          simp [Cls, hc]
        · have hc : ¬ ∃ mo', g.obligations.val = [mo'] ∧ toPos mo'.position = toPos label ∧
              ∃ args, toPat mo'.pattern = .app (symbol) args ∧ ∀ a ∈ args, a = .omega := by
            rintro ⟨mo', hmo', -, args', hf'', hall'⟩
            rw [hmo, List.cons.injEq] at hmo'
            obtain ⟨rfl, -⟩ := hmo'
            rw [hf', Pat.app.injEq] at hf''
            obtain ⟨-, rfl⟩ := hf''
            exact hall fun a ha => hall' _ (by rw [← havm]; exact List.mem_map_of_mem ha)
          simp only [hall, decide_false, Bool.false_eq_true, ite_false, h1, Std.bind_ok]
          by_cases hD : ∃ mo ∈ g.obligations.val, toPos mo.position = toPos label ∧
              (toPat mo.pattern).hd ≠ some (symbol) <;>
            by_cases hA : ∃ mo ∈ g.obligations.val, toPos mo.position = toPos label <;>
            simp [Cls, hc, hD, hA]
      · have hc : ¬ ∃ mo', g.obligations.val = [mo'] ∧ toPos mo'.position = toPos label ∧
            ∃ args, toPat mo'.pattern = .app (symbol) args ∧ ∀ a ∈ args, a = .omega := by
          rintro ⟨mo', hmo', -, args', hf'', -⟩
          rw [hmo, List.cons.injEq] at hmo'
          obtain ⟨rfl, -⟩ := hmo'
          exact hh (by simp [hf'', Pat.hd])
        simp only [hh, decide_false, Bool.false_eq_true, ite_false, h2, Std.bind_ok]
        by_cases hD : ∃ mo ∈ g.obligations.val, toPos mo.position = toPos label ∧
            (toPat mo.pattern).hd ≠ some (symbol) <;>
          by_cases hA : ∃ mo ∈ g.obligations.val, toPos mo.position = toPos label <;>
          simp [Cls, hc, hD, hA]
    · have hc : ¬ ∃ mo', g.obligations.val = [mo'] ∧ toPos mo'.position = toPos label ∧
          ∃ args, toPat mo'.pattern = .app (symbol) args ∧ ∀ a ∈ args, a = .omega := by
        rintro ⟨mo', hmo', hp', -⟩
        rw [hmo, List.cons.injEq] at hmo'
        obtain ⟨rfl, -⟩ := hmo'
        exact hp hp'
      simp only [hp, decide_false, Bool.false_eq_true, ite_false, h3, Std.bind_ok]
      by_cases hD : ∃ mo ∈ g.obligations.val, toPos mo.position = toPos label ∧
          (toPat mo.pattern).hd ≠ some (symbol) <;>
        by_cases hA : ∃ mo ∈ g.obligations.val, toPos mo.position = toPos label <;>
        simp [Cls, hc, hD, hA]
  · have hlen : ¬ alloc.vec.Vec.len g.obligations = 1#usize := by
      intro h; apply hl; have := congrArg UScalar.val h; simpa using this
    have hc : ¬ ∃ mo', g.obligations.val = [mo'] ∧ toPos mo'.position = toPos label ∧
        ∃ args, toPat mo'.pattern = .app (symbol) args ∧ ∀ a ∈ args, a = .omega := by
      rintro ⟨mo', hmo', -⟩; exact hl (by simp [hmo'])
    simp only [hlen, ite_false, h4, Std.bind_ok]
    by_cases hD : ∃ mo ∈ g.obligations.val, toPos mo.position = toPos label ∧
        (toPat mo.pattern).hd ≠ some (symbol) <;>
      by_cases hA : ∃ mo ∈ g.obligations.val, toPos mo.position = toPos label <;>
      simp [Cls, hc, hD, hA]

/-! ### `reduce_obligation` and `reduce_obligations` -/

/-- The obligations for the arguments `args` of a pattern at position `p` that are not `ω`, the
first argument having number `i`. -/
def argList (p : Position) : List (Pat F) → ℕ → List (At F)
  | [], _ => []
  | a :: ts, i => (if a = .omega then [] else [⟨a, p ++ [i]⟩]) ++ argList p ts (i + 1)

theorem argList_append (p : Position) (xs : List (Pat F)) (a : Pat F) (i : ℕ) :
    argList p (xs ++ [a]) i =
      argList p xs i ++ (if a = .omega then [] else [⟨a, p ++ [i + xs.length]⟩]) := by
  induction xs generalizing i with
  | nil => simp [argList]
  | cons x xs ih =>
    simp only [List.cons_append, argList, ih, List.append_assoc, List.length_cons,
      show i + 1 + xs.length = i + (xs.length + 1) by omega]

/-- `MatchObligation::clone` keeps the pattern (as read by `toPat`) and the indices. -/
theorem obl_clone_ok (mo : MatchObligation) :
    ∃ mo', merc_sabre.set_automaton.automaton.MatchObligation.Insts.CoreCloneClone.clone mo =
      ok mo' ∧ toPat mo'.pattern = toPat mo.pattern ∧ idx mo'.position = idx mo.position ∧
      mo'.pattern = mo.pattern := by
  have he := merc_data.data_expression.inner.DataExpression.clone_spec mo.pattern
  obtain ⟨p, hp, hpv⟩ := pos_clone_ok mo.position
  exact ⟨{ pattern := mo.pattern, position := p }, by
    simp [merc_sabre.set_automaton.automaton.MatchObligation.Insts.CoreCloneClone.clone, he, hp],
    rfl, hpv, rfl⟩

/-- The positions of the obligations `os` either occur in `old` or extend `p` by one index. -/
def NewOrOld (old : List MatchObligation) (p : DataPosition) (x : MatchObligation) : Prop :=
  x ∈ old ∨ (idx x.position).length = (idx p).length + 1

/-- `reduce_obligation` appends the obligations for the arguments of `mo` that are not `ω`. -/
theorem reduce_obligation_ok (mo : MatchObligation) (arity : Std.Usize)
    (new : alloc.vec.Vec MatchObligation) (f : F) (args : List (Pat F))
    (hpat : toPat mo.pattern = .app f args) (hD : Dom mo.pattern) (har : args.length ≤ arity.val)
    (hb : (idx mo.position).length < Std.Usize.max)
    (hlen : new.val.length + args.length ≤ Std.Usize.max) :
    ∃ new', merc_sabre.set_automaton.automaton.State.reduce_obligation mo arity new = ok new' ∧
      new'.val.map (absObl) = new.val.map (absObl) ++ argList (toPos mo.position) args 1 ∧
      new'.val.length ≤ new.val.length + args.length ∧
      (∀ x ∈ new'.val, NewOrOld new.val mo.position x) ∧
      (∀ x ∈ new'.val, x ∈ new.val ∨ Dom x.pattern) := by
  obtain ⟨av, hav, havm, havd⟩ := toPat_arguments _ _ _ hD hpat
  have hlav : av.val.length = args.length := by rw [← havm, List.length_map]
  have hle : alloc.vec.Vec.len av ≤ arity := by
    rw [UScalar.le_equiv]; simp [hlav, har]
  apply exists_ok_of_spec
  simp only [merc_sabre.set_automaton.automaton.State.reduce_obligation, hav, Std.bind_ok,
    massert, hle, ite_true]
  unfold merc_sabre.set_automaton.automaton.State.reduce_obligation_loop
  apply loop.spec_decr_nat
    (fun (q : alloc.vec.Vec MatchObligation × Std.Usize) => av.val.length - q.2.val)
    (fun q => q.2.val ≤ av.val.length ∧
      q.1.val.map (absObl) = new.val.map (absObl) ++
        argList (toPos mo.position) ((av.val.take q.2.val).map toPat) 1 ∧
      q.1.val.length ≤ new.val.length + q.2.val ∧
      (∀ x ∈ q.1.val, NewOrOld new.val mo.position x) ∧
      (∀ x ∈ q.1.val, x ∈ new.val ∨ Dom x.pattern))
  · rintro ⟨n, i⟩ ⟨hi, hn, hnl, hno, hndom⟩
    dsimp only at hi hn hnl hno hndom
    unfold merc_sabre.set_automaton.automaton.State.reduce_obligation_loop.body
    by_cases h : i.val < av.val.length
    · obtain ⟨j, hj, hjv⟩ := usize_succ_ok i (by have := av.property; scalar_tac)
      have htake : (av.val.take (i.val + 1)).map toPat =
          (av.val.take i.val).map toPat ++ [toPat av.val[i.val]] := by
        rw [List.take_succ_eq_append_getElem h, List.map_append, List.map_singleton]
      by_cases e : toPat av.val[i.val] = .omega
      · simp only [(vec_len_lt av i).2 h, ite_true, vec_index_ok av i h, Std.bind_ok,
          is_variable _ (havd _ (List.getElem_mem h)), e, decide_true, hj, WP.spec_ok]
        refine ⟨⟨by omega, ?_, by omega, hno, hndom⟩, by omega⟩
        rw [hjv, htake, argList_append, hn]
        simp [e]
      · obtain ⟨p1, hp1, hp1v⟩ := pos_clone_ok mo.position
        obtain ⟨p2, hp2, hp2v⟩ := pos_push_ok p1 j (by rw [hp1v]; exact hb)
        have hd1 := merc_data.data_expression.inner.DataExpression.clone_spec av.val[i.val]
        have hpush : n.val.length < Std.Usize.max := by omega
        obtain ⟨n1, hn1, hn1v⟩ := exists_ok_of_spec (alloc.vec.Vec.push_spec n
          ({ pattern := av.val[i.val], position := p2 } : MatchObligation) hpush)
        simp only [(vec_len_lt av i).2 h, ite_true, vec_index_ok av i h, Std.bind_ok,
          is_variable _ (havd _ (List.getElem_mem h)), e, decide_false, Bool.false_eq_true, ite_false, hj, hp1, hp2, hd1, hn1,
          WP.spec_ok]
        refine ⟨⟨by omega, ?_, by rw [hn1v]; simp; omega, ?_, ?_⟩, by omega⟩
        · rw [hjv, htake, argList_append, hn1v, List.map_append, hn]
          simp only [e, ite_false, List.map_cons, List.map_nil, List.append_assoc,
            List.length_map, List.length_take, absObl]
          congr 3
          rw [toPos_eq, hp2v, hp1v, List.map_append, ← toPos_eq]
          simp [hjv, Nat.min_eq_left (le_of_lt h)]
          omega
        · intro x hx
          rw [hn1v, List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact hno x hx
          · exact Or.inr (by simp [hp2v, hp1v])
        · intro x hx
          rw [hn1v, List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact hndom x hx
          · exact Or.inr (havd _ (List.getElem_mem h))
    · have h' : ¬ i < alloc.vec.Vec.len av := fun h'' => h ((vec_len_lt av i).1 h'')
      simp only [h', ite_false, WP.spec_ok]
      have : i.val = av.val.length := by omega
      rw [this, List.take_length, havm] at hn
      rw [this, hlav] at hnl
      exact ⟨hn, hnl, hno, hndom⟩
  · exact ⟨by simp, by simp [argList], by simp, fun x hx => Or.inl hx, fun x hx => Or.inl hx⟩

/-- What `reduce_obligations` does to one obligation, read as `ℓ@p`: an obligation at the label
`l` with head `f` is replaced by the obligations for its arguments that are not `ω`. -/
def redObl (f : F) (l : Position) (a : At F) : List (At F) :=
  if a.pos = l ∧ a.pat.hd = some f then
    match a.pat with
    | .app _ args => argList a.pos args 1
    | .omega => []
  else [a]

theorem absObl_toPos (mo : MatchObligation) : (absObl mo).pos = toPos mo.position := rfl

/-- Two obligations of a list with distinct positions that are both at `l` are the same one. -/
theorem not_mem_take_of_nodup (os : List MatchObligation) (i : ℕ) (h : i < os.length)
    (hnd : (os.map (toPos ·.position)).Nodup) (l : Position)
    (hi : toPos os[i].position = l) : ¬ ∃ mo ∈ os.take i, toPos mo.position = l := by
  rintro ⟨mo, hmo, hml⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hmo
  simp only [List.length_take] at hj
  have hj' : j < os.length := by omega
  have e : (os.map (toPos ·.position))[j]'(by simpa using hj') =
      (os.map (toPos ·.position))[i]'(by simpa using h) := by
    simp only [List.getElem_map, List.getElem_take] at hml ⊢
    rw [hml, hi]
  have := (List.Nodup.getElem_inj_iff hnd).1 e
  omega

/-- `reduce_obligations` reduces every obligation as `redObl` says. -/
theorem reduce_obligations_ok (ar : F → ℕ) (mg : MatchGoal) (symbol : DataFunctionSymbol)
    (label : DataPosition) (arity : Std.Usize) (har : arity.val = ar (symbol))
    (hwf : ∀ mo ∈ mg.obligations.val, toPat mo.pattern ≠ .omega ∧ (toPat mo.pattern).WF ar)
    (hdom : ∀ mo ∈ mg.obligations.val, Dom mo.pattern)
    (hnd : (mg.obligations.val.map (toPos ·.position)).Nodup)
    (hb : ∀ mo ∈ mg.obligations.val, Bounded mo.position)
    (hlab : (toPos label).length + 1 < Std.Usize.max)
    (hsmall : mg.obligations.val.length + arity.val < Std.Usize.max) :
    ∃ n, merc_sabre.set_automaton.automaton.State.reduce_obligations mg symbol label arity =
      ok n ∧ n.val.map (absObl) =
        (mg.obligations.val.map (absObl)).flatMap (redObl (symbol) (toPos label)) ∧
      (∀ x ∈ n.val, Bounded x.position) ∧
      (∀ x ∈ n.val, Dom x.pattern) := by
  apply exists_ok_of_spec
  unfold merc_sabre.set_automaton.automaton.State.reduce_obligations
    merc_sabre.set_automaton.automaton.State.reduce_obligations_loop
  apply loop.spec_decr_nat
    (fun (q : alloc.vec.Vec MatchObligation × Std.Usize) => mg.obligations.val.length - q.2.val)
    (fun q => q.2.val ≤ mg.obligations.val.length ∧
      q.1.val.map (absObl) = ((mg.obligations.val.take q.2.val).map (absObl)).flatMap (redObl (symbol) (toPos label)) ∧
      q.1.val.length ≤ q.2.val + (if ∃ mo ∈ mg.obligations.val.take q.2.val, toPos mo.position = toPos label
        then arity.val else 0) ∧
      (∀ x ∈ q.1.val, Bounded x.position) ∧
      (∀ x ∈ q.1.val, Dom x.pattern))
  · rintro ⟨n, i⟩ ⟨hi, hn, hnl, hnb, hndom⟩
    dsimp only at hi hn hnl hnb hndom
    unfold merc_sabre.set_automaton.automaton.State.reduce_obligations_loop.body
    by_cases h : i.val < mg.obligations.val.length
    · obtain ⟨j, hj, hjv⟩ := usize_succ_ok i (by have := mg.obligations.property; scalar_tac)
      have hmem : mg.obligations.val[i.val] ∈ mg.obligations.val := List.getElem_mem h
      obtain ⟨hne, hwfm⟩ := hwf _ hmem
      have hflat : ((mg.obligations.val.take (i.val + 1)).map (absObl)).flatMap (redObl (symbol) (toPos label)) =
          ((mg.obligations.val.take i.val).map (absObl)).flatMap (redObl (symbol) (toPos label)) ++
            redObl (symbol) (toPos label) (absObl mg.obligations.val[i.val]) := by
        rw [List.take_succ_eq_append_getElem h, List.map_append, List.flatMap_append]
        simp
      by_cases hr : (toPat mg.obligations.val[i.val].pattern).hd = some (symbol) ∧ toPos mg.obligations.val[i.val].position = toPos label
      · obtain ⟨f', args, hf'⟩ := toPat_app _ hne
        have hff : f' = symbol := by simpa [hf', Pat.hd] using hr.1
        subst f'
        have hargs : args.length = arity.val := by
          rw [har]; simp only [hf', Pat.WF] at hwfm; exact hwfm.1
        have hnot := not_mem_take_of_nodup mg.obligations.val i.val h hnd (toPos label) hr.2
        rw [ite_eq_right hnot] at hnl
        have hbi : (idx mg.obligations.val[i.val].position).length < Std.Usize.max := hb _ hmem
        obtain ⟨n1, hn1, hn1v, hn1l, hn1o, hn1d⟩ := reduce_obligation_ok mg.obligations.val[i.val] arity n (symbol) args hf'
          (hdom _ (List.getElem_mem _))
          (by omega) hbi (by omega)
        simp only [(vec_len_lt mg.obligations i).2 h, ite_true,
          vec_index_ok mg.obligations i h, Std.bind_ok, is_reduced_ok _ symbol label hne,
          hr, and_self, decide_true, hn1, hj, WP.spec_ok]
        refine ⟨⟨by omega, ?_, ?_, ?_, ?_⟩, by omega⟩
        · rw [hjv, hflat, hn1v, hn]
          congr 1
          simp [redObl, absObl, hf', hr.2, Pat.hd]
        · have hyes : ∃ mo ∈ mg.obligations.val.take (i.val + 1), toPos mo.position = toPos label :=
            (exists_take_succ mg.obligations.val i.val h _).2 (Or.inr hr.2)
          simp only [hjv, hyes, ite_true]
          omega
        · intro x hx
          rcases hn1o x hx with hx | hx
          · exact hnb x hx
          · show (idx x.position).length < Std.Usize.max
            rw [hx]
            have : (idx mg.obligations.val[i.val].position).length = (toPos label).length := by
              rw [← length_toPos, hr.2]
            omega
        · intro x hx
          rcases hn1d x hx with hx | hx
          · exact hndom x hx
          · exact hx
      · obtain ⟨mo1, hmo1, hmo1p, hmo1i, hmo1eq⟩ := obl_clone_ok mg.obligations.val[i.val]
        have hpush : n.val.length < Std.Usize.max := by
          split_ifs at hnl <;> omega
        obtain ⟨n1, hn1, hn1v⟩ := exists_ok_of_spec (alloc.vec.Vec.push_spec n mo1 hpush)
        have hrd : decide ((toPat mg.obligations.val[i.val].pattern).hd = some (symbol) ∧
            toPos mg.obligations.val[i.val].position = toPos label) = false := decide_eq_false hr
        simp only [(vec_len_lt mg.obligations i).2 h, ite_true,
          vec_index_ok mg.obligations i h, Std.bind_ok, is_reduced_ok _ symbol label hne,
          hrd, Bool.false_eq_true, ite_false, hmo1, hn1, hj, WP.spec_ok]
        refine ⟨⟨by omega, ?_, ?_, ?_, ?_⟩, by omega⟩
        · rw [hjv, hflat, hn1v, List.map_append, hn]
          congr 1
          have e1 : absObl mo1 = absObl mg.obligations.val[i.val] := by
            simp [absObl, hmo1p, toPos_eq, hmo1i]
          have hcond : ¬ ((absObl mg.obligations.val[i.val]).pos = toPos label ∧
              (absObl mg.obligations.val[i.val]).pat.hd = some (symbol)) :=
            fun hh => hr ⟨hh.2, hh.1⟩
          rw [redObl, ite_eq_right hcond]
          simp [e1]
        · have hmono : (∃ mo ∈ mg.obligations.val.take i.val, toPos mo.position = toPos label) →
              ∃ mo ∈ mg.obligations.val.take (i.val + 1), toPos mo.position = toPos label :=
            fun ha => (exists_take_succ mg.obligations.val i.val h _).2 (Or.inl ha)
          simp only [hjv, hn1v, List.length_append, List.length_singleton]
          by_cases ha : ∃ mo ∈ mg.obligations.val.take i.val, toPos mo.position = toPos label
          · rw [ite_eq_left ha] at hnl
            simp only [hmono ha, ite_true]
            omega
          · rw [ite_eq_right ha] at hnl
            split_ifs <;> omega
        · intro x hx
          rw [hn1v, List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact hnb x hx
          · show (idx x.position).length < Std.Usize.max
            rw [hmo1i]; exact hb _ hmem
        · intro x hx
          rw [hn1v, List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact hndom x hx
          · rw [hmo1eq]; exact hdom _ hmem
    · have h' : ¬ i < alloc.vec.Vec.len mg.obligations :=
        fun h'' => h ((vec_len_lt mg.obligations i).1 h'')
      simp only [h', ite_false, WP.spec_ok]
      have : i.val = mg.obligations.val.length := by omega
      rw [this, List.take_length] at hn
      exact ⟨hn, hnb, hndom⟩
  · exact ⟨by simp, by simp, by simp, by simp, by simp⟩

/-! ### Cloning and sorting -/

theorem mapM_with_length_rel {α : Type} (clone : α → Result α) (R : α → α → Prop) :
    ∀ (l : List α), (∀ x ∈ l, ∃ y, clone x = ok y ∧ R x y) →
      ∃ l', List.mapM_with_length clone l = ok l' ∧ List.Forall₂ R l l'.val
  | [], _ => ⟨⟨[], rfl⟩, rfl, List.Forall₂.nil⟩
  | a :: ts, h => by
    obtain ⟨⟨lv, lp⟩, hl, hR⟩ := mapM_with_length_rel clone R ts
      (fun x hx => h x (List.mem_cons_of_mem _ hx))
    obtain ⟨y, hy, hay⟩ := h a List.mem_cons_self
    refine ⟨⟨y :: lv, by simp [lp]⟩, ?_, List.Forall₂.cons hay hR⟩
    simp only [List.mapM_with_length, hl, hy, Std.bind_tc_ok]
    rfl

/-- `Vec::clone` with an element clone that gives `R`-related elements. -/
theorem vec_clone_rel {α : Type} (inst : core.clone.Clone α) (R : α → α → Prop)
    (v : alloc.vec.Vec α) (h : ∀ x ∈ v.val, ∃ y, inst.clone x = ok y ∧ R x y) :
    ∃ v', alloc.vec.CloneVec.clone inst v = ok v' ∧ List.Forall₂ R v.val v'.val := by
  obtain ⟨l', hl', hR⟩ := mapM_with_length_rel inst.clone R v.val h
  have hl'' : List.mapM_with_length inst.clone v.slice.val = ok l' := hl'
  apply exists_ok_of_spec
  unfold alloc.vec.CloneVec.clone Slice.clone List.clone
  apply WP.spec_bind (Pₘ := fun (s : Slice α) => s.val = l'.val)
  · apply WP.spec_bind (spec_of_ok hl'' (p := fun x => x = l') rfl)
    intro s' hs'
    rw [WP.spec_ok, hs', Slice.from_val]
  · intro s hs
    rw [WP.spec_ok]
    show List.Forall₂ R v.val s.val
    rw [hs]; exact hR

theorem forall₂_map {α γ : Type} {R : α → α → Prop} {F : α → γ}
    {l l' : List α} (h : List.Forall₂ R l l') (hR : ∀ x y, R x y → F y = F x) :
    l'.map F = l.map F := by
  induction h with
  | nil => rfl
  | cons hxy _ ih => simp [hR _ _ hxy, ih]

/-- What a clone of an obligation keeps. -/
def OblSame (mo mo' : MatchObligation) : Prop :=
  absObl mo' = absObl mo ∧ idx mo'.position = idx mo.position ∧ mo'.pattern = mo.pattern

/-- `MatchGoal::clone` keeps the goal as the theory reads it, the counter, and the obligations
elementwise. -/
theorem goal_clone_ok (g : MatchGoal) :
    ∃ g', merc_sabre.set_automaton.match_goal.MatchGoal.Insts.CoreCloneClone.clone g = ok g' ∧
      List.Forall₂ (OblSame) g.obligations.val g'.obligations.val ∧
      absAnn g'.announcement = absAnn g.announcement ∧
      idx g'.announcement.position = idx g.announcement.position ∧
      g'.announcement.symbols_seen = g.announcement.symbols_seen ∧
      g'.announcement.rule = g.announcement.rule := by
  obtain ⟨v, hv, hvR⟩ := vec_clone_rel
    merc_sabre.set_automaton.automaton.MatchObligation.Insts.CoreCloneClone (OblSame)
    g.obligations (fun mo _ => by
      obtain ⟨mo', h1, h2, h3, h4⟩ := obl_clone_ok mo
      exact ⟨mo', h1, by simp [absObl, h2, toPos_eq, h3], h3, h4⟩)
  obtain ⟨r, hr, hrv⟩ := rule_clone g.announcement.rule
  obtain ⟨p, hp, hpv⟩ := pos_clone_ok g.announcement.position
  have hrr : r = g.announcement.rule :=
    Result.ok_injective (hr.symm.trans (merc_sabre.rewrite_specification.Rule.clone_spec _))
  refine ⟨⟨v, ⟨r, p, g.announcement.symbols_seen⟩⟩, ?_, hvR, ?_, hpv, rfl, hrr⟩
  · simp only [merc_sabre.set_automaton.match_goal.MatchGoal.Insts.CoreCloneClone.clone,
      merc_sabre.set_automaton.automaton.MatchAnnouncement.Insts.CoreCloneClone.clone, hv, hr, hp,
      Std.bind_ok, Std.lift]
  · simp [absAnn, hrv, toPos_eq, hpv]

theorem absGoal_of_clone {g g' : MatchGoal}
    (h1 : List.Forall₂ (OblSame) g.obligations.val g'.obligations.val)
    (h2 : absAnn g'.announcement = absAnn g.announcement) : absGoal g' = absGoal g := by
  simp only [absGoal, h2, forall₂_map h1 (fun x y h => h.1)]

theorem ordUsize_total : core.cmp.Ord.IsTotalOrder core.cmp.OrdUsize := by
  have hc : ∀ a b : Std.Usize, core.cmp.OrdUsize.cmp a b = ok (compare a.val b.val) :=
    fun _ _ => rfl
  refine ⟨fun a b => ⟨_, hc a b⟩, fun a b => ?_, fun a b c => ?_⟩
  · rw [hc, hc]
    simp only [ok.injEq, compare_gt_iff_gt, compare_lt_iff_lt]
  · rw [hc, hc, hc]
    simp only [ne_eq, ok.injEq, compare_gt_iff_gt, not_lt]
    intro h1 h2
    omega

/-- The key of the sort in `compute_derivative`: the length of the position. -/
def posLenKey (mo : MatchObligation) : Std.Usize :=
  open Classical in
  if h : ∃ l, merc_sabre.utilities.data_position.DataPosition.len mo.position = ok l then
    Classical.choose h else 0#usize

/-- `sort_unstable_by_key(|mo| mo.position.len())` permutes the obligations. -/
theorem sort_by_len_ok (s : Slice MatchObligation) (hb : ∀ x ∈ s.val, Bounded x.position) :
    ∃ s1, core.slice.Slice.sort_unstable_by_key
      merc_sabre.set_automaton.automaton.State.compute_derivative.closure.Insts.CoreOpsFunctionFnMutTupleShared2MatchObligationUsize
      core.cmp.OrdUsize s () = ok s1 ∧ List.Perm s1.val s.val := by
  obtain ⟨s1, h1, h2, -⟩ := core.slice.Slice.sort_unstable_by_key_spec
    merc_sabre.set_automaton.automaton.State.compute_derivative.closure.Insts.CoreOpsFunctionFnMutTupleShared2MatchObligationUsize
    core.cmp.OrdUsize ordUsize_total core.cmp.OrdUsize_ltAgrees s () posLenKey (fun a ha => by
      obtain ⟨l, hl, -⟩ := len_ok a.position (hb a ha)
      have hex : ∃ l', merc_sabre.utilities.data_position.DataPosition.len a.position = ok l' :=
        ⟨l, hl⟩
      have hk : posLenKey a = l := by
        simp only [posLenKey, dite_eq_left hex]
        have e := (Classical.choose_spec hex).symm.trans hl
        simpa using e
      show (do let i ← merc_sabre.utilities.data_position.DataPosition.len a.position
               ok (i, ())) = _
      rw [hl, Std.bind_tc_ok, hk])
  exact ⟨s1, h1, h2⟩

/-! ### Patterns and argument lists -/

theorem at_app_succ (f : F) (args : List (Pat F)) (j : ℕ) :
    (Pat.app f args).at [j + 1] = args[j]? := by
  induction args generalizing j with
  | nil => simp [Pat.at, Pat.atArgs]
  | cons t ts ih =>
    cases j with
    | zero => simp [Pat.at, Pat.atArgs]
    | succ j =>
      have := ih j
      simp only [Pat.at] at this ⊢
      simpa [Pat.atArgs] using this

theorem mem_argList (p : Position) (x : At F) : ∀ (args : List (Pat F)) (k : ℕ),
    x ∈ argList p args k ↔
      ∃ j, ∃ h : j < args.length, args[j] ≠ .omega ∧ x = ⟨args[j], p ++ [k + j]⟩
  | [], k => by simp [argList]
  | a :: ts, k => by
    rw [argList, List.mem_append, mem_argList p x ts (k + 1)]
    constructor
    · rintro (h | ⟨j, hj, hne, rfl⟩)
      · by_cases ha : a = .omega
        · simp [ha] at h
        · simp only [ha, ite_false, List.mem_singleton] at h
          exact ⟨0, by simp, by simpa using ha, by simp [h]⟩
      · refine ⟨j + 1, by simp; omega, by simpa using hne, ?_⟩
        simp only [List.getElem_cons_succ]
        congr 3; omega
    · rintro ⟨j, hj, hne, rfl⟩
      cases j with
      | zero =>
        left
        simp only [List.getElem_cons_zero] at hne ⊢
        simp [hne]
      | succ j =>
        right
        refine ⟨j, by simp at hj; omega, by simpa using hne, ?_⟩
        simp only [List.getElem_cons_succ]
        congr 3; omega

theorem argList_eq_nil (p : Position) : ∀ (args : List (Pat F)) (k : ℕ),
    argList p args k = [] ↔ ∀ a ∈ args, a = .omega
  | [], k => by simp [argList]
  | a :: ts, k => by
    rw [argList, List.append_eq_nil_iff, argList_eq_nil p ts (k + 1)]
    by_cases ha : a = .omega <;> simp [ha]

theorem redObl_eq_nil (f : F) (l : Position) (a : At F) :
    redObl f l a = [] ↔ a.pos = l ∧ ∃ args, a.pat = .app f args ∧ ∀ x ∈ args, x = .omega := by
  obtain ⟨pa, q⟩ := a
  unfold redObl
  by_cases h : q = l ∧ pa.hd = some f
  · obtain ⟨rfl, hh⟩ := h
    cases pa with
    | omega => simp [Pat.hd] at hh
    | app g args =>
      simp only [Pat.hd, Option.some.injEq] at hh
      subst hh
      simp [Pat.hd, argList_eq_nil]
  · rw [ite_eq_right h]
    simp only [reduceCtorEq, false_iff, not_and, not_exists]
    rintro rfl args rfl -
    exact h ⟨rfl, rfl⟩

/-- On obligations at `l` that all have head `f` and arity `ar f`, `redObl` is `reduce`. -/
theorem redObl_toFinset (ar : F → ℕ) (f : F) (l : Position) (A : List (At F))
    (hA : ∀ a ∈ A, a.pos = l → ∃ args, a.pat = .app f args ∧ args.length = ar f) :
    (A.flatMap (redObl f l)).toFinset = reduce ar A.toFinset f l := by
  ext x
  simp only [List.mem_toFinset, List.mem_flatMap, reduce, Finset.mem_union, Finset.mem_filter,
    Finset.mem_biUnion, Finset.mem_image, Finset.mem_range, List.mem_toFinset]
  constructor
  · rintro ⟨a, ha, hx⟩
    by_cases hal : a.pos = l
    · obtain ⟨args, h1, h2⟩ := hA a ha hal
      right
      have hr : redObl f l a = argList a.pos args 1 := by
        unfold redObl; rw [ite_eq_left ⟨hal, by rw [h1]; rfl⟩, h1]
      rw [hr, mem_argList] at hx
      obtain ⟨j, hj, hne, rfl⟩ := hx
      refine ⟨a, ⟨ha, hal⟩, j + 1, ⟨j, by omega, rfl⟩, ?_⟩
      rw [argAt, h1, at_app_succ, List.getElem?_eq_getElem hj]
      simp only [hne, ite_false, Finset.mem_singleton, hal]
      congr 3; omega
    · left
      have hr : redObl f l a = [a] := by unfold redObl; rw [ite_eq_right (fun h => hal h.1)]
      rw [hr, List.mem_singleton] at hx
      subst hx
      exact ⟨ha, hal⟩
  · rintro (⟨ha, hal⟩ | ⟨a, ⟨ha, hal⟩, i, ⟨j, hj, rfl⟩, hx⟩)
    · refine ⟨x, ha, ?_⟩
      unfold redObl; rw [ite_eq_right (fun h => hal h.1)]; simp
    · obtain ⟨args, h1, h2⟩ := hA a ha hal
      refine ⟨a, ha, ?_⟩
      have hr : redObl f l a = argList a.pos args 1 := by
        unfold redObl; rw [ite_eq_left ⟨hal, by rw [h1]; rfl⟩, h1]
      rw [hr, mem_argList]
      rw [argAt, h1, at_app_succ, List.getElem?_eq_getElem (by omega)] at hx
      by_cases hne : args[j]'(by omega) = .omega
      · simp [hne] at hx
      · simp only [hne, ite_false, Finset.mem_singleton] at hx
        refine ⟨j, by omega, hne, ?_⟩
        rw [hx, hal]
        congr 3; omega

/-! ### The classification read on the theory -/

instance : DecidableEq merc_sabre.set_automaton.automaton.MatchGoalClassification := fun a b => by
  cases a <;> cases b <;>
    first | exact isTrue rfl | exact isFalse (fun h => merc_sabre.set_automaton.automaton.MatchGoalClassification.noConfusion h)

/-- The hypotheses on a goal under which the classification agrees with the theory. -/
def GoalOK (ar : F → ℕ) (g : MatchGoal) : Prop :=
  (g.obligations.val.map (toPos ·.position)).Nodup ∧ g.obligations.val ≠ [] ∧
  ∀ mo ∈ g.obligations.val, toPat mo.pattern ≠ .omega ∧ (toPat mo.pattern).WF ar

theorem mem_pos_absGoal (g : MatchGoal) (l : Position) :
    l ∈ pos (absGoal g).obligations ↔ ∃ mo ∈ g.obligations.val, toPos mo.position = l := by
  simp [pos, absGoal, absObl]

theorem q_absGoal (g : MatchGoal) (f : F) (l : Position) :
    (∃ a ∈ (absGoal g).obligations, a.pos = l ∧ a.pat.hd = some f) ↔
      ∃ mo ∈ g.obligations.val, toPos mo.position = l ∧ (toPat mo.pattern).hd = some f := by
  simp [absGoal, absObl]

theorem same_of_nodup {g : MatchGoal} (hnd : (g.obligations.val.map (toPos ·.position)).Nodup)
    {mo mo' : MatchObligation} (h : mo ∈ g.obligations.val) (h' : mo' ∈ g.obligations.val)
    (e : toPos mo.position = toPos mo'.position) : mo = mo' :=
  List.inj_on_of_nodup_map hnd h h' e

theorem app_of_hd {ar : F → ℕ} {f : F} {e : DataExpression} (h1 : toPat e ≠ .omega)
    (h2 : (toPat e).WF ar) (h3 : (toPat e).hd = some f) :
    ∃ args, toPat e = .app f args ∧ args.length = ar f := by
  obtain ⟨g, args, hga⟩ := toPat_app e h1
  rw [hga] at h2 h3
  simp only [Pat.hd, Option.some.injEq] at h3
  subst h3
  exact ⟨args, hga, by simpa [Pat.WF] using h2.1⟩

theorem cls_completed_iff_C (f : F) (l : Position) (g : MatchGoal) :
    Cls f l g = .Completed ↔ ∃ mo, g.obligations.val = [mo] ∧ toPos mo.position = l ∧
      ∃ args, toPat mo.pattern = .app f args ∧ ∀ a ∈ args, a = .omega := by
  unfold Cls; split_ifs with h1 h2 h3 <;> simp_all

/-- No obligation remains after the reduction exactly when the goal is completed. -/
theorem flat_nil_iff (ar : F → ℕ) (f : F) (l : Position) (g : MatchGoal) (hg : GoalOK ar g) :
    (g.obligations.val.map (absObl)).flatMap (redObl f l) = [] ↔ Cls f l g = .Completed := by
  rw [cls_completed_iff_C, List.flatMap_eq_nil_iff]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    redObl_eq_nil, absObl]
  constructor
  · intro h
    obtain ⟨hnd, hne, -⟩ := hg
    obtain ⟨mo, rest, hos⟩ := List.exists_cons_of_ne_nil hne
    refine ⟨mo, ?_, (h mo (by simp [hos])).1, (h mo (by simp [hos])).2⟩
    rw [hos]
    cases rest with
    | nil => rfl
    | cons mo2 rest =>
      exfalso
      rw [hos] at hnd
      simp only [List.map_cons, List.nodup_cons, List.mem_cons, List.mem_map] at hnd
      exact hnd.1 (Or.inl ((h mo (by simp [hos])).1.trans (h mo2 (by simp [hos])).1.symm))
  · rintro ⟨mo, hos, hl, hargs⟩ mo' hmo'
    rw [hos, List.mem_singleton] at hmo'
    subst hmo'
    exact ⟨hl, hargs⟩

theorem cls_completed_iff (ar : F → ℕ) (f : F) (l : Position) (g : MatchGoal)
    (hg : GoalOK ar g) :
    Cls f l g = .Completed ↔ (absGoal g).obligations = {⟨shallow ar f, l⟩} := by
  rw [cls_completed_iff_C]
  constructor
  · rintro ⟨mo, hos, hl, args, ha, hom⟩
    have hwf := (hg.2.2 mo (by simp [hos])).2
    rw [ha] at hwf
    have hlen : args.length = ar f := by simpa [Pat.WF] using hwf.1
    have : args = List.replicate (ar f) .omega := List.eq_replicate_iff.2 ⟨hlen, hom⟩
    simp [absGoal, hos, absObl, ha, hl, this, shallow]
  · intro h
    obtain ⟨hnd, hne, -⟩ := hg
    have hall : ∀ mo ∈ g.obligations.val, absObl mo = ⟨shallow ar f, l⟩ := by
      intro mo hmo
      have : absObl mo ∈ (absGoal g).obligations := by simp [absGoal]; exact ⟨mo, hmo, rfl⟩
      rw [h, Finset.mem_singleton] at this
      exact this
    obtain ⟨mo, rest, hos⟩ := List.exists_cons_of_ne_nil hne
    have h1 := hall mo (by simp [hos])
    simp only [absObl, At.mk.injEq] at h1
    refine ⟨mo, ?_, h1.2, List.replicate (ar f) .omega, h1.1, fun a ha => (List.mem_replicate.1 ha).2⟩
    rw [hos]
    cases rest with
    | nil => rfl
    | cons mo2 rest =>
      exfalso
      have h2 := hall mo2 (by simp [hos])
      simp only [absObl, At.mk.injEq] at h2
      rw [hos] at hnd
      simp only [List.map_cons, List.nodup_cons, List.mem_cons, List.mem_map] at hnd
      exact hnd.1 (Or.inl (h1.2.trans h2.2.symm))

theorem cls_unchanged_iff (f : F) (l : Position) (g : MatchGoal) :
    Cls f l g = .Unchanged ↔ l ∉ pos (absGoal g).obligations := by
  rw [mem_pos_absGoal]
  unfold Cls
  split_ifs with h1 h2 h3
  · simp only [false_iff, not_not]
    obtain ⟨mo, hos, hl, -⟩ := h1
    exact ⟨mo, by simp [hos], hl⟩
  · simp only [false_iff, not_not]
    obtain ⟨mo, hmo, hl, -⟩ := h2
    exact ⟨mo, hmo, hl⟩
  · simp only [false_iff, not_not]
    exact h3
  · simp only [true_iff]
    exact h3

/-- Under the reducibility condition of `deriv`, the obligations at `l` are `f(…)` of arity
`ar f`. -/
theorem atl_of_q (ar : F → ℕ) (f : F) (l : Position) (g : MatchGoal) (hg : GoalOK ar g)
    (hq : ∃ mo ∈ g.obligations.val, toPos mo.position = l ∧ (toPat mo.pattern).hd = some f) :
    ∀ a ∈ g.obligations.val.map (absObl), a.pos = l →
      ∃ args, a.pat = .app f args ∧ args.length = ar f := by
  obtain ⟨mo, hmo, hl, hh⟩ := hq
  intro a ha hal
  obtain ⟨mo', hmo', rfl⟩ := List.mem_map.1 ha
  have e : mo = mo' := same_of_nodup hg.1 hmo hmo' (hl.trans hal.symm)
  subst e
  exact app_of_hd (hg.2.2 mo hmo).1 (hg.2.2 mo hmo).2 hh

theorem cls_reducible_iff (ar : F → ℕ) (f : F) (l : Position) (g : MatchGoal)
    (hg : GoalOK ar g) :
    Cls f l g = .Reducible ↔
      (∃ mo ∈ g.obligations.val, toPos mo.position = l ∧ (toPat mo.pattern).hd = some f) ∧
      (g.obligations.val.map (absObl)).flatMap (redObl f l) ≠ [] := by
  rw [Ne, flat_nil_iff ar f l g hg]
  constructor
  · intro h
    refine ⟨?_, by rw [h]; exact fun h' => nomatch h'⟩
    unfold Cls at h
    split_ifs at h with h1 h2 h3
    obtain ⟨mo, hmo, hl⟩ := h3
    refine ⟨mo, hmo, hl, ?_⟩
    by_contra hh
    exact h2 ⟨mo, hmo, hl, hh⟩
  · rintro ⟨⟨mo, hmo, hl, hh⟩, hc⟩
    rw [cls_completed_iff_C] at hc
    unfold Cls
    rw [ite_eq_right hc, ite_eq_right, ite_eq_left ⟨mo, hmo, hl⟩]
    rintro ⟨mo', hmo', hl', hh'⟩
    exact hh' ((same_of_nodup hg.1 hmo hmo' (hl.trans hl'.symm)) ▸ hh)

/-! ### From lists of goals to states -/

theorem toFinset_filter_map {α β γ : Type} [DecidableEq β] [DecidableEq γ] (gs : List α)
    (A : α → β) (p : α → Bool) (P : β → Prop) [DecidablePred P]
    (hp : ∀ g ∈ gs, p g = true ↔ P (A g)) (k : α → γ) (h : β → γ)
    (hk : ∀ g ∈ gs, p g = true → k g = h (A g)) :
    ((gs.filter p).map k).toFinset = ((gs.map A).toFinset.filter P).image h := by
  ext y
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter, Finset.mem_image,
    Finset.mem_filter]
  constructor
  · rintro ⟨g, ⟨hg, hpg⟩, rfl⟩
    exact ⟨A g, ⟨⟨g, hg, rfl⟩, (hp g hg).1 hpg⟩, (hk g hg hpg).symm⟩
  · rintro ⟨b, ⟨⟨g, hg, rfl⟩, hP⟩, rfl⟩
    exact ⟨g, ⟨hg, (hp g hg).2 hP⟩, hk g hg ((hp g hg).2 hP)⟩

/-- A reducible goal as the theory reduces it. -/
def redGoal (f : F) (l : Position) (g : MatchGoal) : Goal F :=
  ⟨((g.obligations.val.map (absObl)).flatMap (redObl f l)).toFinset, absAnn g.announcement⟩

/-- The completed, unchanged and reduced goals computed from the goals `pre`. -/
def DRel (f : F) (l : Position) (pre c u r : List MatchGoal) : Prop :=
  c.map (absGoal) = (pre.filter (fun g => decide (Cls f l g = .Completed))).map (absGoal) ∧
  u.map (absGoal) = (pre.filter (fun g => decide (Cls f l g = .Unchanged))).map (absGoal) ∧
  r.map (absGoal) = (pre.filter (fun g => decide (Cls f l g = .Reducible))).map (redGoal f l)

theorem drel_deriv (ar : F → ℕ) (f : F) (l : Position) (gs c u r : List MatchGoal)
    (hg : ∀ g ∈ gs, GoalOK ar g) (h : DRel f l gs c u r) :
    absGoals (u ++ r) = deriv ar ∅ (absGoals gs) l f ∧
    (absGoals c).image Goal.announcement = eta ar (absGoals gs) l f := by
  obtain ⟨hc, hu, hr⟩ := h
  constructor
  · rw [absGoals, List.map_append, List.toFinset_append, hu, hr, deriv, Finset.biUnion_empty,
      Finset.union_empty, absGoals]
    congr 1
    · rw [toFinset_filter_map gs (absGoal) _ (fun G => l ∉ pos G.obligations)
        (fun g _ => by rw [decide_eq_true_iff]; exact cls_unchanged_iff f l g)
        (absGoal) id (fun _ _ _ => rfl), Finset.image_id]
    · have hiff : ∀ g ∈ gs, decide (Cls f l g = .Reducible) = true ↔
          ((∃ a ∈ (absGoal g).obligations, a.pos = l ∧ a.pat.hd = some f) ∧
            reduce ar (absGoal g).obligations f l ≠ ∅) := by
        intro g hgs
        rw [decide_eq_true_iff, cls_reducible_iff ar f l g (hg g hgs), q_absGoal]
        constructor
        · rintro ⟨hq, hne⟩
          refine ⟨hq, ?_⟩
          rw [show (absGoal g).obligations = (g.obligations.val.map (absObl)).toFinset from rfl,
            ← redObl_toFinset ar f l _ (atl_of_q ar f l g (hg g hgs) hq)]
          simpa [List.toFinset_eq_empty_iff] using hne
        · rintro ⟨hq, hne⟩
          refine ⟨hq, ?_⟩
          rw [show (absGoal g).obligations = (g.obligations.val.map (absObl)).toFinset from rfl,
            ← redObl_toFinset ar f l _ (atl_of_q ar f l g (hg g hgs) hq)] at hne
          simpa [List.toFinset_eq_empty_iff] using hne
      rw [toFinset_filter_map gs (absGoal) _
        (fun G : Goal F => (∃ a ∈ G.obligations, a.pos = l ∧ a.pat.hd = some f) ∧ reduce ar G.obligations f l ≠ ∅)
        hiff (redGoal f l)
        (fun G => ⟨reduce ar G.obligations f l, G.announcement⟩) ?_]
      · ext y
        simp only [Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨G, ⟨hG, hq, hne⟩, rfl⟩
          exact ⟨⟨G, ⟨hG, hq⟩, rfl⟩, hne⟩
        · rintro ⟨⟨G, ⟨hG, hq⟩, rfl⟩, hne⟩
          exact ⟨G, ⟨hG, hq, hne⟩, rfl⟩
      · intro g hgs hp
        have hq := ((hiff g hgs).1 hp).1
        rw [q_absGoal] at hq
        simp only [redGoal]
        rw [redObl_toFinset ar f l _ (atl_of_q ar f l g (hg g hgs) hq)]
        rfl
  · rw [absGoals, hc, eta, toFinset_filter_map gs (absGoal) _
      (fun G => G.obligations = {⟨shallow ar f, l⟩})
      (fun g hgs => by rw [decide_eq_true_iff]; exact cls_completed_iff ar f l g (hg g hgs))
      (absGoal) id (fun _ _ _ => rfl), Finset.image_id, absGoals]

theorem drel_length {f : F} {l : Position} {pre c u r : List MatchGoal}
    (h : DRel f l pre c u r) :
    c.length ≤ pre.length ∧ u.length ≤ pre.length ∧ r.length ≤ pre.length := by
  obtain ⟨hc, hu, hr⟩ := h
  have e1 := congrArg List.length hc
  have e2 := congrArg List.length hu
  have e3 := congrArg List.length hr
  simp only [List.length_map] at e1 e2 e3
  exact ⟨e1 ▸ List.length_filter_le _ _, e2 ▸ List.length_filter_le _ _,
    e3 ▸ List.length_filter_le _ _⟩

theorem drel_completed {f : F} {l : Position} {pre c u r : List MatchGoal} {g g' : MatchGoal}
    (hc : Cls f l g = .Completed) (hg : absGoal g' = absGoal g)
    (h : DRel f l pre c u r) : DRel f l (pre ++ [g]) (c ++ [g']) u r := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩ <;> simp [List.filter_append, hc, h1, h2, h3, hg]

theorem drel_discarded {f : F} {l : Position} {pre c u r : List MatchGoal} {g : MatchGoal}
    (hc : Cls f l g = .Discarded) (h : DRel f l pre c u r) :
    DRel f l (pre ++ [g]) c u r := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩ <;> simp [List.filter_append, hc, h1, h2, h3]

theorem drel_unchanged {f : F} {l : Position} {pre c u r : List MatchGoal} {g g' : MatchGoal}
    (hc : Cls f l g = .Unchanged) (hg : absGoal g' = absGoal g)
    (h : DRel f l pre c u r) : DRel f l (pre ++ [g]) c (u ++ [g']) r := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩ <;> simp [List.filter_append, hc, h1, h2, h3, hg]

theorem drel_reducible {f : F} {l : Position} {pre c u r : List MatchGoal} {g g' : MatchGoal}
    (hc : Cls f l g = .Reducible) (hg : absGoal g' = redGoal f l g)
    (h : DRel f l pre c u r) : DRel f l (pre ++ [g]) c u (r ++ [g']) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩ <;> simp [List.filter_append, hc, h1, h2, h3, hg]

/-- The obligation counts of the unchanged and reduced goals computed from the goals `pre`. -/
def DCount (f : F) (l : Position) (pre u r : List MatchGoal) : Prop :=
  List.Forall₂ (fun g g' : MatchGoal => g'.obligations.val.length = g.obligations.val.length)
    (pre.filter (fun g => decide (Cls f l g = .Unchanged))) u ∧
  List.Forall₂ (fun g g' : MatchGoal => g'.obligations.val.length =
      ((g.obligations.val.map (absObl)).flatMap (redObl f l)).length)
    (pre.filter (fun g => decide (Cls f l g = .Reducible))) r

theorem dcount_other {f : F} {l : Position} {pre u r : List MatchGoal} {g : MatchGoal}
    (hu : Cls f l g ≠ .Unchanged) (hr : Cls f l g ≠ .Reducible)
    (h : DCount f l pre u r) : DCount f l (pre ++ [g]) u r := by
  obtain ⟨h1, h2⟩ := h
  exact ⟨by simpa [List.filter_append, hu] using h1, by simpa [List.filter_append, hr] using h2⟩

theorem dcount_unchanged {f : F} {l : Position} {pre u r : List MatchGoal} {g g' : MatchGoal}
    (hc : Cls f l g = .Unchanged)
    (hg : g'.obligations.val.length = g.obligations.val.length)
    (h : DCount f l pre u r) : DCount f l (pre ++ [g]) (u ++ [g']) r := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · simpa [List.filter_append, hc] using List.rel_append h1 (List.Forall₂.cons hg .nil)
  · simpa [List.filter_append, hc] using h2

theorem dcount_reducible {f : F} {l : Position} {pre u r : List MatchGoal} {g g' : MatchGoal}
    (hc : Cls f l g = .Reducible)
    (hg : g'.obligations.val.length =
      ((g.obligations.val.map (absObl)).flatMap (redObl f l)).length)
    (h : DCount f l pre u r) : DCount f l (pre ++ [g]) u (r ++ [g']) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · simpa [List.filter_append, hc] using h1
  · simpa [List.filter_append, hc] using List.rel_append h2 (List.Forall₂.cons hg .nil)

/-! ### The loop of `compute_derivative` -/

theorem push_ok {α : Type} (v : alloc.vec.Vec α) (x : α) (h : v.val.length < Std.Usize.max) :
    ∃ v', alloc.vec.Vec.push v x = ok v' ∧ v'.val = v.val ++ [x] :=
  exists_ok_of_spec (alloc.vec.Vec.push_spec v x h)

theorem ne_ok (a b : DataExpression) : ∃ r,
    core.cmp.PartialEq.ne.trait_default
      merc_data.data_expression.inner.DataExpression.Insts.CoreCmpPartialEqDataExpression a b =
      ok r := by
  obtain ⟨r, hr⟩ := expr_eq a b
  obtain ⟨v, hv, -⟩ := exists_ok_of_spec (p := fun _ => True) (m :=
    core.cmp.PartialEq.ne.trait_default
      merc_data.data_expression.inner.DataExpression.Insts.CoreCmpPartialEqDataExpression a b) (by
    unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
    apply WP.spec_bind (spec_of_ok hr (p := fun _ => True) trivial)
    intro x _
    rw [WP.spec_ok]
    trivial)
  exact ⟨v, hv⟩

/-- The rule and position of the announcement of a goal. -/
def ruleAnn (g : MatchGoal) : Rule × Position := (g.announcement.rule, toPos g.announcement.position)

/-- The completed goals keep the rules and positions of their announcements. -/
def DRelR (f : F) (l : Position) (pre c : List MatchGoal) : Prop :=
  c.map ruleAnn = (pre.filter (fun g => decide (Cls f l g = .Completed))).map ruleAnn

theorem drelR_completed {f : F} {l : Position} {pre c : List MatchGoal} {g g' : MatchGoal}
    (hc : Cls f l g = .Completed) (hg : ruleAnn g' = ruleAnn g) (h : DRelR f l pre c) :
    DRelR f l (pre ++ [g]) (c ++ [g']) := by
  unfold DRelR at *
  simp [List.filter_append, hc, h, hg]

theorem drelR_other {f : F} {l : Position} {pre c : List MatchGoal} {g : MatchGoal}
    (hc : Cls f l g ≠ .Completed) (h : DRelR f l pre c) : DRelR f l (pre ++ [g]) c := by
  unfold DRelR at *
  simp [List.filter_append, hc, h]

/-- The rule and abstracted goal of a match goal. -/
def ruleGoal (g : MatchGoal) : Rule × Goal F := (g.announcement.rule, absGoal g)

/-- The rule and reduced abstracted goal of a reducible match goal. -/
def redRuleGoal (f : F) (l : Position) (g : MatchGoal) : Rule × Goal F :=
  (g.announcement.rule, redGoal f l g)

/-- The unchanged and reduced goals preserve both the rule and the abstracted goal. -/
def DRelG (f : F) (l : Position) (pre u r : List MatchGoal) : Prop :=
  u.map ruleGoal = (pre.filter (fun g => decide (Cls f l g = .Unchanged))).map ruleGoal ∧
  r.map ruleGoal = (pre.filter (fun g => decide (Cls f l g = .Reducible))).map (redRuleGoal f l)

private theorem drelG_other {f : F} {l : Position} {pre u r : List MatchGoal} {g : MatchGoal}
    (h1 : Cls f l g ≠ .Unchanged) (h2 : Cls f l g ≠ .Reducible) (h : DRelG f l pre u r) :
    DRelG f l (pre ++ [g]) u r := by
  unfold DRelG at *
  simp [List.filter_append, h1, h2, h.1, h.2]

private theorem drelG_unchanged {f : F} {l : Position} {pre u r : List MatchGoal} {g g' : MatchGoal}
    (hc : Cls f l g = .Unchanged) (hg : ruleGoal g' = ruleGoal g) (h : DRelG f l pre u r) :
    DRelG f l (pre ++ [g]) (u ++ [g']) r := by
  unfold DRelG at *
  simp [List.filter_append, hc, h.1, h.2, hg]

private theorem drelG_reducible {f : F} {l : Position} {pre u r : List MatchGoal} {g g' : MatchGoal}
    (hc : Cls f l g = .Reducible) (hg : ruleGoal g' = redRuleGoal f l g) (h : DRelG f l pre u r) :
    DRelG f l (pre ++ [g]) u (r ++ [g']) := by
  unfold DRelG at *
  simp [List.filter_append, hc, h.1, h.2, hg]

/-- Every goal of `xs` has the rule and position of a goal of `pre`. -/
def Traced (pre xs : List MatchGoal) : Prop := ∀ g ∈ xs, ∃ g0 ∈ pre, ruleAnn g = ruleAnn g0

theorem traced_mono {pre xs : List MatchGoal} (ys : List MatchGoal) (h : Traced pre xs) :
    Traced (pre ++ ys) xs := fun g hg => by
  obtain ⟨g0, hg0, e⟩ := h g hg
  exact ⟨g0, List.mem_append_left _ hg0, e⟩

theorem traced_push {pre xs : List MatchGoal} {g g' : MatchGoal} (h : Traced pre xs)
    (hg : ruleAnn g' = ruleAnn g) : Traced (pre ++ [g]) (xs ++ [g']) := by
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · exact traced_mono _ h x hx
  · rw [List.mem_singleton.1 hx]; exact ⟨g, by simp, hg⟩

/-- Every goal in `xs` has distinct obligation positions and obligation patterns in `Dom`. -/
def OblGood (xs : List MatchGoal) : Prop :=
  ∀ g ∈ xs, (g.obligations.val.map (toPos ·.position)).Nodup ∧
    ∀ mo ∈ g.obligations.val, Dom mo.pattern

theorem argList_mem_pos {p : Position} :
    ∀ {args : List (Pat F)} {k : ℕ} {a : At F}, a ∈ argList p args k →
      ∃ j, k ≤ j ∧ a.pos = p ++ [j]
  | [], _, _, h => by simp [argList] at h
  | x :: xs, k, a, h => by
    simp only [argList, List.mem_append] at h
    rcases h with h | h
    · by_cases hx : x = .omega
      · simp [hx] at h
      · simp only [hx, ite_false, List.mem_singleton] at h
        exact ⟨k, le_refl _, by rw [h]⟩
    · obtain ⟨j, hj, hp⟩ := argList_mem_pos h
      exact ⟨j, by agrind, hp⟩

theorem argList_pos_nodup (p : Position) :
    ∀ (args : List (Pat F)) (k : ℕ), ((argList p args k).map (·.pos)).Nodup
  | [], _ => by simp [argList]
  | x :: xs, k => by
    have ih := argList_pos_nodup p xs (k + 1)
    by_cases hx : x = .omega
    · simp [argList, hx, ih]
    · simp only [argList, hx, ite_false, List.map_cons,
        List.cons_append, List.nil_append, List.nodup_cons, List.mem_map]
      refine ⟨?_, ih⟩
      rintro ⟨a, ha, hp⟩
      obtain ⟨j, hj, hjp⟩ := argList_mem_pos ha
      rw [hjp] at hp
      have hjk : j = k := by simpa using hp
      agrind

theorem redObl_mem_pos {f : F} {l : Position} {a b : At F} (h : b ∈ redObl f l a) :
    b.pos = a.pos ∨ (a.pos = l ∧ ∃ j, b.pos = l ++ [j]) := by
  unfold redObl at h
  split_ifs at h with hc
  · cases ha : a.pat with
    | omega => simp [ha] at h
    | app g args =>
      simp only [ha] at h
      obtain ⟨j, -, hp⟩ := argList_mem_pos h
      exact Or.inr ⟨hc.1, j, by rw [hp, hc.1]⟩
  · simp only [List.mem_singleton] at h
    exact Or.inl (by rw [h])

theorem redObl_pos_nodup (f : F) (l : Position) (a : At F) :
    ((redObl f l a).map (·.pos)).Nodup := by
  unfold redObl
  split_ifs with hc
  · cases a.pat with
    | omega => simp
    | app g args => exact argList_pos_nodup a.pos args 1
  · simp

theorem flatMap_redObl_pos_nodup (f : F) (l : Position) :
    ∀ (A : List (At F)), (A.map (·.pos)).Nodup →
      (∀ a ∈ A, Position.Comparable a.pos l → a.pos = l) →
      ((A.flatMap (redObl f l)).map (·.pos)).Nodup
  | [], _, _ => by simp
  | a :: A, hnd, hcmp => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    have ih := flatMap_redObl_pos_nodup f l A hnd.2 (fun b hb => hcmp b (List.mem_cons_of_mem _ hb))
    rw [List.flatMap_cons, List.map_append, List.nodup_append]
    refine ⟨redObl_pos_nodup f l a, ih, ?_⟩
    intro p1 hp1 p2 hp2 heq
    subst heq
    rw [List.mem_map] at hp1 hp2
    obtain ⟨b1, hb1, rfl⟩ := hp1
    obtain ⟨b2, hb2, hb2e⟩ := hp2
    rw [List.mem_flatMap] at hb2
    obtain ⟨c, hcA, hb2c⟩ := hb2
    have hca : c.pos ≠ a.pos := fun e => hnd.1 ⟨c, hcA, e⟩
    rcases redObl_mem_pos hb1 with h1 | ⟨ha_l, j1, h1⟩
    · rcases redObl_mem_pos hb2c with h2 | ⟨hc_l, j2, h2⟩
      · exact hca (by rw [← h2, hb2e, h1])
      · have hac : Position.Comparable a.pos l := by
          rw [← h1, ← hb2e, h2]; exact Or.inl (List.prefix_append l [j2])
        have ha_eq : a.pos = l := hcmp a List.mem_cons_self hac
        exact hca (hc_l.trans ha_eq.symm)
    · rcases redObl_mem_pos hb2c with h2 | ⟨hc_l, j2, h2⟩
      · have hcc : Position.Comparable c.pos l := by
          rw [← h2, hb2e, h1]; exact Or.inl (List.prefix_append l [j1])
        have hc_eq : c.pos = l := hcmp c (List.mem_cons_of_mem _ hcA) hcc
        exact hca (hc_eq.trans ha_l.symm)
      · exact hca (hc_l.trans ha_l.symm)

/-- The invariant of the loop: the first `g` goals have been distributed. -/
def DInv (gs : List MatchGoal) (f : F) (l : Position)
    (st : alloc.vec.Vec MatchGoal × alloc.vec.Vec MatchGoal × alloc.vec.Vec MatchGoal ×
      Std.Usize) : Prop :=
  st.2.2.2.val ≤ gs.length ∧
    DRel f l (gs.take st.2.2.2.val) st.1.val st.2.1.val st.2.2.1.val ∧
    DCount f l (gs.take st.2.2.2.val) st.2.1.val st.2.2.1.val ∧
    DRelR f l (gs.take st.2.2.2.val) st.1.val ∧
    Traced (gs.take st.2.2.2.val) st.2.1.val ∧ Traced (gs.take st.2.2.2.val) st.2.2.1.val ∧
    OblGood st.2.1.val ∧ OblGood st.2.2.1.val ∧
    DRelG f l (gs.take st.2.2.2.val) st.2.1.val st.2.2.1.val

theorem deriv_body_spec (ar : F → ℕ) (s : SAState) (symbol : DataFunctionSymbol)
    (arity : Std.Usize) (har : arity.val = ar (symbol)) (hinv : StepInv ar s)
    (hs : Small s arity) (c u r : alloc.vec.Vec MatchGoal) (g : Std.Usize)
    (hst : DInv s.match_goals.val (symbol) (toPos s.label) (c, u, r, g)) :
    merc_sabre.set_automaton.automaton.State.compute_derivative_loop.body s symbol arity c u r g
      ⦃ res => match res with
        | .done y => DRel (symbol) (toPos s.label) s.match_goals.val y.1.val y.2.1.val
            y.2.2.val ∧
            DCount (symbol) (toPos s.label) s.match_goals.val y.2.1.val y.2.2.val ∧
            DRelR (symbol) (toPos s.label) s.match_goals.val y.1.val ∧
            Traced s.match_goals.val y.2.1.val ∧ Traced s.match_goals.val y.2.2.val ∧
            OblGood y.2.1.val ∧ OblGood y.2.2.val ∧
            DRelG (symbol) (toPos s.label) s.match_goals.val y.2.1.val y.2.2.val
        | .cont x' => DInv s.match_goals.val (symbol) (toPos s.label) x' ∧
            s.match_goals.val.length - x'.2.2.2.val < s.match_goals.val.length - g.val ⦄ := by
  obtain ⟨hle, hd, hdc, hdr, htu, htr, hgu, hgr, hdg⟩ := hst
  dsimp only at hle hd hdc
  unfold merc_sabre.set_automaton.automaton.State.compute_derivative_loop.body
  by_cases h : g.val < s.match_goals.val.length
  · have hmax := s.match_goals.property
    obtain ⟨j, hj, hjv⟩ := usize_succ_ok g (by scalar_tac)
    have hmem : s.match_goals.val[g.val] ∈ s.match_goals.val := List.getElem_mem h
    have hwf : ∀ mo ∈ (s.match_goals.val[g.val]).obligations.val,
        toPat mo.pattern ≠ .omega := fun mo hmo => ((hinv.obl hmem) mo hmo).1
    have hgood : GoalOK ar s.match_goals.val[g.val] :=
      ⟨(hinv.distinct _ hmem).1, (hinv.distinct _ hmem).2, (hinv.obl hmem)⟩
    obtain ⟨hlc, hlu, hlr⟩ := drel_length hd
    simp only [List.length_take] at hlc hlu hlr
    have htake : s.match_goals.val.take (g.val + 1) =
        s.match_goals.val.take g.val ++ [s.match_goals.val[g.val]] :=
      List.take_succ_eq_append_getElem h
    simp only [(vec_len_lt _ _).2 h, ite_true, vec_index_ok _ _ h, Std.bind_ok,
      classify_ok _ symbol s.label hwf (hinv.oblDom hmem)]
    apply WP.spec_bind (Pₘ := fun (t : alloc.vec.Vec MatchGoal × alloc.vec.Vec MatchGoal ×
        alloc.vec.Vec MatchGoal) =>
      DRel (symbol) (toPos s.label) (s.match_goals.val.take (g.val + 1)) t.1.val
        t.2.1.val t.2.2.val ∧
      DCount (symbol) (toPos s.label) (s.match_goals.val.take (g.val + 1)) t.2.1.val
        t.2.2.val ∧
      DRelR (symbol) (toPos s.label) (s.match_goals.val.take (g.val + 1)) t.1.val ∧
      Traced (s.match_goals.val.take (g.val + 1)) t.2.1.val ∧
      Traced (s.match_goals.val.take (g.val + 1)) t.2.2.val ∧
      OblGood t.2.1.val ∧ OblGood t.2.2.val ∧
      DRelG (symbol) (toPos s.label) (s.match_goals.val.take (g.val + 1)) t.2.1.val t.2.2.val)
    · rw [htake]
      cases hc : Cls (symbol) (toPos s.label) s.match_goals.val[g.val] with
      | Completed =>
        obtain ⟨g', hg', hR, hann, hpos, -, hrule⟩ := goal_clone_ok s.match_goals.val[g.val]
        obtain ⟨c', hc', hcv⟩ := push_ok c g' (by scalar_tac)
        simp only [hg', hc', Std.bind_ok, WP.spec_ok]
        rw [hcv]
        exact ⟨drel_completed hc (absGoal_of_clone hR hann) hd,
          dcount_other (by rw [hc]; decide) (by rw [hc]; decide) hdc,
          drelR_completed hc (by simp [ruleAnn, hrule, toPos_eq, hpos]) hdr,
          traced_mono _ htu, traced_mono _ htr, hgu, hgr,
          drelG_other (by rw [hc]; decide) (by rw [hc]; decide) hdg⟩
      | Discarded =>
        simp only [WP.spec_ok]
        exact ⟨drel_discarded hc hd,
          dcount_other (by rw [hc]; decide) (by rw [hc]; decide) hdc,
          drelR_other (by rw [hc]; decide) hdr, traced_mono _ htu, traced_mono _ htr, hgu, hgr,
          drelG_other (by rw [hc]; decide) (by rw [hc]; decide) hdg⟩
      | Unchanged =>
        obtain ⟨g', hg', hR, hann, hpos, hss, hrule⟩ := goal_clone_ok s.match_goals.val[g.val]
        have hlen0 : (0#usize).val < g'.obligations.val.length := by
          rw [← hR.length_eq]; simpa using List.length_pos_iff.2 hgood.2.1
        obtain ⟨b, hb⟩ := ne_ok g'.announcement.rule.lhs
          (g'.obligations.val[(0#usize).val]'hlen0).pattern
        obtain ⟨k, hk, -⟩ := usize_succ_ok g'.announcement.symbols_seen
          (by rw [hss]; exact (hs.2 _ hmem).1)
        have hif : (if b = true then g'.announcement.symbols_seen + 1#usize
            else ok g'.announcement.symbols_seen) =
            ok (if b = true then k else g'.announcement.symbols_seen) := by
          cases b <;> simp [hk]
        obtain ⟨u', hu', huv⟩ := push_ok u
          { g' with announcement := { g'.announcement with
              symbols_seen := if b = true then k else g'.announcement.symbols_seen } }
          (by scalar_tac)
        simp only [hg', Std.bind_ok, vec_index_ok _ _ hlen0, hb, hif, hu',
          WP.spec_ok]
        rw [huv]
        have hgu' : OblGood (u.val ++ [{ g' with announcement := { g'.announcement with
            symbols_seen := if b = true then k else g'.announcement.symbols_seen } }]) := by
          intro x hx
          rcases List.mem_append.1 hx with hx | hx
          · exact hgu x hx
          · rw [List.mem_singleton.1 hx]
            have hpos_eq : g'.obligations.val.map (toPos ·.position) =
                (s.match_goals.val[g.val]).obligations.val.map (toPos ·.position) :=
              forall₂_map hR (fun _ _ h => by simp [toPos_eq, h.2.1])
            refine ⟨by rw [hpos_eq]; exact hgood.1, fun mo hmo => ?_⟩
            obtain ⟨idx_m, hidx_m, rfl⟩ := List.getElem_of_mem hmo
            have hidx_l : idx_m < (s.match_goals.val[g.val]).obligations.val.length := by
              rw [hR.length_eq]; exact hidx_m
            have hsame : OblSame ((s.match_goals.val[g.val]).obligations.val[idx_m])
                (g'.obligations.val[idx_m]) := (List.forall₂_iff_get.1 hR).2 idx_m hidx_l hidx_m
            rw [hsame.2.2]
            exact hinv.oblDom hmem _ (List.getElem_mem hidx_l)
        exact ⟨drel_unchanged hc (by rw [← absGoal_of_clone hR hann]; rfl) hd,
          dcount_unchanged hc hR.length_eq.symm hdc, drelR_other (by rw [hc]; decide) hdr,
          traced_push htu (by simp [ruleAnn, hrule, toPos_eq, hpos]), traced_mono _ htr, hgu', hgr,
          drelG_unchanged hc (by
            simp only [ruleGoal, Prod.mk.injEq]
            exact ⟨hrule, by rw [← absGoal_of_clone hR hann]; rfl⟩) hdg⟩
      | Reducible =>
        obtain ⟨n, hn, hnv, hnb, hndom⟩ := reduce_obligations_ok ar _ symbol s.label arity har
          (hinv.obl hmem) (hinv.oblDom hmem) hgood.1 (hinv.bounded.2 _ hmem).2 hs.1 (hs.2 _ hmem).2
        obtain ⟨s1, hs1, hperm⟩ := sort_by_len_ok n.slice hnb
        obtain ⟨g', hg', hR, hann, hpos, hss, hrule⟩ := goal_clone_ok s.match_goals.val[g.val]
        obtain ⟨k, hk, -⟩ := usize_succ_ok g'.announcement.symbols_seen
          (by rw [hss]; exact (hs.2 _ hmem).1)
        obtain ⟨r', hr', hrv⟩ := push_ok r
          ({ obligations := { slice := s1 },
             announcement := { g'.announcement with symbols_seen := k } } : MatchGoal)
          (by scalar_tac)
        simp only [hn, Std.bind_ok, Std.lift, alloc.vec.Vec.deref_mut]
        show WP.spec (do
          let s1 ← core.slice.Slice.sort_unstable_by_key
            merc_sabre.set_automaton.automaton.State.compute_derivative.closure.Insts.CoreOpsFunctionFnMutTupleShared2MatchObligationUsize
            core.cmp.OrdUsize n.slice ()
          let mg1 ← merc_sabre.set_automaton.match_goal.MatchGoal.Insts.CoreCloneClone.clone
            (s.match_goals.val[g.val]'h)
          let i1 ← mg1.announcement.symbols_seen + 1#usize
          let v6 ← alloc.vec.Vec.push r
            (⟨⟨s1⟩, ⟨mg1.announcement.rule, mg1.announcement.position, i1⟩⟩ : MatchGoal)
          ok (c, u, v6)) _
        simp only [hs1, hg', hk, hr', Std.bind_ok, WP.spec_ok]
        rw [hrv]
        have hgr' : OblGood (r.val ++
            [⟨⟨s1⟩, ⟨g'.announcement.rule, g'.announcement.position, k⟩⟩]) := by
          intro x hx
          rcases List.mem_append.1 hx with hx | hx
          · exact hgr x hx
          · rw [List.mem_singleton.1 hx]
            have hnd_n : (n.val.map (toPos ·.position)).Nodup := by
              have hmap : n.val.map (toPos ·.position) = (n.val.map absObl).map (·.pos) := by
                rw [List.map_map]; rfl
              rw [hmap, hnv]
              apply flatMap_redObl_pos_nodup symbol (toPos s.label)
              · rw [List.map_map]; exact hgood.1
              · intro a ha hc_a
                obtain ⟨mo, hmo, rfl⟩ := List.mem_map.1 ha
                exact hinv.comparable_label _ hmem mo hmo hc_a
            refine ⟨(hperm.map (toPos ·.position)).nodup_iff.2 hnd_n, fun mo hmo => ?_⟩
            exact hndom mo (hperm.subset hmo)
        have habs_red : absGoal ⟨⟨s1⟩, ⟨g'.announcement.rule, g'.announcement.position, k⟩⟩ =
            redGoal symbol (toPos s.label) s.match_goals.val[g.val] := by
          show (⟨(s1.val.map (absObl)).toFinset, absAnn g'.announcement⟩ : Goal _) = _
          rw [redGoal, ← hnv, hann]
          congr 1
          exact List.toFinset_eq_of_perm _ _ (hperm.map _)
        refine ⟨drel_reducible hc habs_red hd, dcount_reducible hc ?_ hdc,
          drelR_other (by rw [hc]; decide) hdr, traced_mono _ htu,
          traced_push htr (by simp [ruleAnn, hrule, toPos_eq, hpos]), hgu, hgr',
          drelG_reducible hc (by simp only [ruleGoal, redRuleGoal, Prod.mk.injEq]; exact ⟨hrule, habs_red⟩) hdg⟩
        show s1.val.length = _
        rw [hperm.length_eq]
        show n.val.length = _
        rw [← hnv, List.length_map]
    · rintro ⟨v3, v4, v5⟩ hP
      simp only [hj, Std.bind_ok]
      show WP.spec (ok (cont (v3, v4, v5, j))) _
      rw [WP.spec_ok]
      refine ⟨⟨by simp only [hjv]; omega, by simp only [hjv]; exact hP⟩, by simp only [hjv]; omega⟩
  · have h' : ¬ g < alloc.vec.Vec.len s.match_goals := fun h'' => h ((vec_len_lt _ _).1 h'')
    simp only [h', ite_false, WP.spec_ok]
    have : g.val = s.match_goals.val.length := by omega
    rw [this, List.take_length] at hd hdc hdr htu htr hdg
    exact ⟨hd, hdc, hdr, htu, htr, hgu, hgr, hdg⟩

theorem deriv_loop_ok (ar : F → ℕ) (s : SAState) (symbol : DataFunctionSymbol)
    (arity : Std.Usize) (har : arity.val = ar (symbol)) (hinv : StepInv ar s)
    (hs : Small s arity) :
    ∃ y, merc_sabre.set_automaton.automaton.State.compute_derivative_loop s symbol arity
      (alloc.vec.Vec.new MatchGoal) (alloc.vec.Vec.new MatchGoal) (alloc.vec.Vec.new MatchGoal)
      0#usize = ok y ∧
      DRel (symbol) (toPos s.label) s.match_goals.val y.1.val y.2.1.val y.2.2.val ∧
      DCount (symbol) (toPos s.label) s.match_goals.val y.2.1.val y.2.2.val ∧
      DRelR (symbol) (toPos s.label) s.match_goals.val y.1.val ∧
      Traced s.match_goals.val y.2.1.val ∧ Traced s.match_goals.val y.2.2.val ∧
      OblGood y.2.1.val ∧ OblGood y.2.2.val ∧
      DRelG (symbol) (toPos s.label) s.match_goals.val y.2.1.val y.2.2.val := by
  apply exists_ok_of_spec
  unfold merc_sabre.set_automaton.automaton.State.compute_derivative_loop
  have : (fun (x : alloc.vec.Vec MatchGoal × alloc.vec.Vec MatchGoal ×
      alloc.vec.Vec MatchGoal × Std.Usize) => match x with
      | (v3, v4, v5, g1) =>
        merc_sabre.set_automaton.automaton.State.compute_derivative_loop.body s symbol arity v3
          v4 v5 g1) = fun p =>
        merc_sabre.set_automaton.automaton.State.compute_derivative_loop.body s symbol arity p.1
          p.2.1 p.2.2.1 p.2.2.2 := by
    funext ⟨a, b, c, d⟩
    rfl
  rw [this]
  apply loop.spec_decr_nat
    (fun (p : alloc.vec.Vec MatchGoal × alloc.vec.Vec MatchGoal × alloc.vec.Vec MatchGoal ×
      Std.Usize) => s.match_goals.val.length - p.2.2.2.val)
    (DInv s.match_goals.val (symbol) (toPos s.label))
  · rintro ⟨c, u, r, g⟩ hst
    refine WP.spec_mono (deriv_body_spec ar s symbol arity har hinv hs c u r g hst) ?_
    rintro (y | x') hp <;> exact hp
  · exact ⟨by simp, by simp [DRel, alloc.vec.Vec.new], by simp [DCount, alloc.vec.Vec.new],
      by simp [DRelR, alloc.vec.Vec.new], by simp [Traced, alloc.vec.Vec.new],
      by simp [Traced, alloc.vec.Vec.new], by simp [OblGood, alloc.vec.Vec.new],
      by simp [OblGood, alloc.vec.Vec.new], by simp [DRelG, alloc.vec.Vec.new]⟩

/-- **`compute_derivative`** computes `deriv` (without fresh goals) and `eta`. -/
theorem compute_derivative_spec (ar : DataFunctionSymbol → ℕ) : ComputeDerivativeSpec ar := by
  intro s symbol arity hinv hs har
  obtain ⟨⟨y1, y2, y3⟩, hy, hd, -, -⟩ := deriv_loop_ok ar s symbol arity har hinv hs
  refine ⟨{ completed := y1, unchanged := y2, reduced := y3 }, ?_,
    drel_deriv ar _ _ _ _ _ _ (fun g hg => ⟨(hinv.distinct g hg).1, (hinv.distinct g hg).2,
      (hinv.obl hg)⟩) hd⟩
  unfold merc_sabre.set_automaton.automaton.State.compute_derivative
  rw [hy]
  simp only [Std.bind_ok]
  rfl

end MercVerified.Sabre.Proofs
