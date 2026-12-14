module

public import MercVerified.Sabre.SetAutomatonStep
public import MercVerified.Sabre.Proofs.IterMut_Proofs
public import MercVerified.Sabre.Proofs.Basic_Proofs
public import Aeneas.Std.WP
import all MercVerified.Sabre.Proofs.IterMut_Proofs
import all MercVerified.Sabre.Proofs.Basic_Proofs
import all Aeneas.Std.SliceIter
import all Aeneas.Std.Slice
import all Aeneas.Std.Alloc.Vec

@[expose] public section

noncomputable section

/-!
# Positions of the set automaton construction

Proofs of the position statements of `MercVerified.Sabre.SetAutomatonStep`:
`PosComparableSpec`, `CommonPrefixLengthSpec`, `RemovePrefixSpec` and `GreatestCommonPrefixSpec`.
They go through the `SmallVec` axioms of `MercVerified/Code/FunsExternalSpecs.lean`.

The statements are drafts that have not been through the `spec-review` skill.

Machine-generated; may be freely edited or regenerated (see AGENTS.md).
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open MercLib.SetAutomaton
open verified
open MercVerified.Sabre

namespace MercVerified.Sabre.Proofs

private theorem prefix_of_take {l1 l2 : List Usize} {i : Nat} (h1 : i = l1.length)
    (htake : l1.take i = l2.take i) : l1 <+: l2 := by
  subst h1
  rw [List.take_length] at htake
  rw [htake]
  exact List.take_prefix _ _

private theorem not_comparable_of_ne {l1 l2 : List Usize} {i : Nat}
    (h1 : i < l1.length) (h2 : i < l2.length) (hne : l1[i] ≠ l2[i]) :
    ¬ Position.Comparable (l1.map (·.val)) (l2.map (·.val)) := by
  have hne' : (l1.map (·.val))[i]'(by simpa using h1) ≠ (l2.map (·.val))[i]'(by simpa using h2) := by
    simp only [List.getElem_map]
    intro h
    exact hne (UScalar.eq_of_val_eq h)
  rintro (h | h)
  · exact hne' (h.getElem (by simpa using h2)).symm
  · exact hne' (h.getElem (by simpa using h1))

private def cmpInv (l1 l2 : List Usize) (i : Usize) : Prop :=
  i.val ≤ l1.length ∧ i.val ≤ l2.length ∧ l1.take i.val = l2.take i.val

theorem pos_comparable_spec : PosComparableSpec := by
  intro p1 p2 hb1 hb2
  obtain ⟨l1, hl1, hlv1⟩ := len_ok p1 hb1
  obtain ⟨l2, hl2, hlv2⟩ := len_ok p2 hb2
  obtain ⟨s1, hs1, hsv1⟩ := indices_ok p1 hb1
  obtain ⟨s2, hs2, hsv2⟩ := indices_ok p2 hb2
  have htoPos1 : toPos p1 = s1.val.map (·.val) := by rw [hsv1]; rfl
  have htoPos2 : toPos p2 = s2.val.map (·.val) := by rw [hsv2]; rfl
  rw [← hsv1] at hlv1
  rw [← hsv2] at hlv2
  apply exists_ok_of_spec
  rw [htoPos1, htoPos2]
  unfold merc_sabre.set_automaton.match_goal.MatchGoal.pos_comparable
    merc_sabre.set_automaton.match_goal.MatchGoal.pos_comparable_loop
  apply loop.spec_decr_nat
    (measure := fun i : Usize => s1.val.length - i.val)
    (inv := cmpInv s1.val s2.val)
  · intro i ⟨hi1, hi2, htake⟩
    unfold merc_sabre.set_automaton.match_goal.MatchGoal.pos_comparable_loop.body
    simp only [hl1, hl2, hs1, hs2]
    by_cases e1 : s1.val.length = i.val
    · have h : l1 = i := UScalar.eq_of_val_eq (by omega)
      simp [h]
      exact Or.inr ((prefix_of_take e1.symm htake).map _)
    · have h : l1 ≠ i := fun h => e1 (by rw [← hlv1, h])
      by_cases e2 : s2.val.length = i.val
      · have h2 : l2 = i := UScalar.eq_of_val_eq (by omega)
        simp [h2]
        exact Or.inl ((prefix_of_take e2.symm htake.symm).map _)
      · have h2 : l2 ≠ i := fun h => e2 (by rw [← hlv2, h])
        have hlt1 : i.val < s1.val.length := by omega
        have hlt2 : i.val < s2.val.length := by omega
        simp [h, h2]
        step*
        · have hv : i2.val = i3.val := by assumption
          have e : s1.val[i.val] = s2.val[i.val] := by
            apply UScalar.eq_of_val_eq; simpa [i2_post, i3_post] using hv
          simp only [cmpInv]
          refine ⟨⟨by omega, by omega, ?_⟩, by omega⟩
          rw [index1_post, List.take_succ_eq_append_getElem hlt1,
            List.take_succ_eq_append_getElem hlt2, htake, e]
        · have hv : ¬ i2.val = i3.val := by assumption
          simp only [Bool.false_eq_true, false_iff]
          refine not_comparable_of_ne hlt1 hlt2 (fun e => hv ?_)
          simp [i2_post, i3_post, e]
  · exact ⟨by simp, by simp, by simp⟩

/-- `lcp a b` has length `i` when `a` and `b` agree on their first `i` elements and stop agreeing
there. -/
private theorem lcp_length (a b : List ℕ) (i : ℕ) (hta : i ≤ a.length) (htb : i ≤ b.length)
    (ht : a.take i = b.take i)
    (hstop : i = a.length ∨ i = b.length ∨ ∃ (h1 : i < a.length) (h2 : i < b.length), a[i] ≠ b[i]) :
    (Position.lcp a b).length = i := by
  induction a generalizing b i with
  | nil => simp at hta; subst hta; simp [Position.lcp]
  | cons x p ih =>
    cases b with
    | nil => simp at htb; subst htb; simp [Position.lcp]
    | cons y q =>
      cases i with
      | zero =>
        rcases hstop with h | h | ⟨_, _, hne⟩
        · simp at h
        · simp at h
        · simp at hne; simp [Position.lcp, hne]
      | succ j =>
        simp only [List.take_succ_cons, List.cons.injEq] at ht
        obtain ⟨rfl, ht⟩ := ht
        simp only [Position.lcp, ite_true, List.length_cons, Nat.add_right_cancel_iff]
        apply ih q j (by simpa using hta) (by simpa using htb) ht
        rcases hstop with h | h | ⟨h1, h2, hne⟩
        · simp at h; exact Or.inl h
        · simp at h; exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨by simpa using h1, by simpa using h2, by simpa using hne⟩)

private def cplInv (l1 l2 : List Usize) (i : Usize) : Prop :=
  i.val ≤ l1.length ∧ i.val ≤ l2.length ∧ l1.take i.val = l2.take i.val

private theorem cpl_done (l1 l2 : List Usize) (i : Usize) (h : cplInv l1 l2 i)
    (hstop : i.val = l1.length ∨ i.val = l2.length ∨
      ∃ (h1 : i.val < l1.length) (h2 : i.val < l2.length), l1[i.val] ≠ l2[i.val]) :
    i.val = (Position.lcp (l1.map (·.val)) (l2.map (·.val))).length := by
  obtain ⟨h1, h2, ht⟩ := h
  symm
  apply lcp_length _ _ _ (by simpa using h1) (by simpa using h2)
    (by rw [← List.map_take, ← List.map_take, ht])
  rcases hstop with h | h | ⟨h1, h2, hne⟩
  · exact Or.inl (by simpa using h)
  · exact Or.inr (Or.inl (by simpa using h))
  · refine Or.inr (Or.inr ⟨by simpa using h1, by simpa using h2, ?_⟩)
    simp only [List.getElem_map]
    exact fun e => hne (UScalar.eq_of_val_eq e)

theorem common_prefix_length_spec : CommonPrefixLengthSpec := by
  intro pos1 pos2
  apply exists_ok_of_spec
  unfold merc_sabre.set_automaton.match_goal.MatchGoal.common_prefix_length
    merc_sabre.set_automaton.match_goal.MatchGoal.common_prefix_length_loop
  apply loop.spec_decr_nat
    (measure := fun i : Usize => pos1.val.length - i.val)
    (inv := cplInv pos1.val pos2.val)
  · intro i hinv
    obtain ⟨hi1, hi2, htake⟩ := hinv
    unfold merc_sabre.set_automaton.match_goal.MatchGoal.common_prefix_length_loop.body
    step*
    · have hl1 : i < pos1.len := by assumption
      have hl2 : i < pos2.len := by assumption
      have he : i3 = i4 := by assumption
      have hlt1 : i.val < pos1.val.length := by simpa using hl1
      have hlt2 : i.val < pos2.val.length := by simpa using hl2
      have e : pos1.val[i.val] = pos2.val[i.val] := by rw [← i3_post, ← i4_post, he]
      simp only [cplInv]
      refine ⟨⟨by omega, by omega, ?_⟩, by omega⟩
      rw [i5_post, List.take_succ_eq_append_getElem hlt1, List.take_succ_eq_append_getElem hlt2,
        htake, e]
    · have hl1 : i < pos1.len := by assumption
      have hl2 : i < pos2.len := by assumption
      have he : ¬ i3 = i4 := by assumption
      have hlt1 : i.val < pos1.val.length := by simpa using hl1
      have hlt2 : i.val < pos2.val.length := by simpa using hl2
      exact cpl_done _ _ _ ⟨hi1, hi2, htake⟩
        (Or.inr (Or.inr ⟨hlt1, hlt2, fun e => he (by rw [i3_post, i4_post, e])⟩))
    · have hl2 : ¬ i < pos2.len := by assumption
      have : ¬ i.val < pos2.val.length := by simpa using hl2
      exact cpl_done _ _ _ ⟨hi1, hi2, htake⟩ (Or.inr (Or.inl (by omega)))
    · have hl1 : ¬ i < pos1.len := by assumption
      have : ¬ i.val < pos1.val.length := by simpa using hl1
      exact cpl_done _ _ _ ⟨hi1, hi2, htake⟩ (Or.inl (by omega))
  · exact ⟨by simp, by simp, by simp⟩


/-! ### `remove_prefix` -/

/-- Removing the first `len` indices of a position, as `remove_prefix` does for each position. -/
private def dropPos (len : Std.Usize) (p : DataPosition) : Result DataPosition := do
  let s ← merc_sabre.utilities.data_position.DataPosition.indices p
  let s1 ← core.slice.index.Slice.index
    (core.slice.index.SliceIndexRangeFromUsizeSlice Std.Usize) s { start := len }
  merc_sabre.utilities.data_position.DataPosition.new s1

private theorem dropPos_ok (len : Std.Usize) (p : DataPosition) (hb : Bounded p)
    (hl : len.val ≤ (toPos p).length) :
    ∃ dp, dropPos len p = ok dp ∧ toPos dp = (toPos p).drop len.val := by
  obtain ⟨s, hs, hsv⟩ := indices_ok p hb
  have hle : len.val ≤ s.length := by
    simp only [Slice.length, hsv]; simpa [toPos, idx] using hl
  obtain ⟨v, hv, hvl⟩ := smallvec.SmallVec.from_usize_spec
    (ArrayT4.Insts.SmallvecArray Std.Usize) (s.drop len)
  refine ⟨{ indices := v }, ?_, ?_⟩
  · simp only [dropPos, hs, Std.bind_ok, Slice.index_SliceIndexRangeFromUsizeSliceInst,
      core.slice.index.SliceIndexRangeFromUsizeSlice.index, ite_eq_left hle,
      merc_sabre.utilities.data_position.DataPosition.new,
      merc_sabre.utilities.position.ExplicitPosition.new, hv]
  · simp only [toPos, hvl, Slice.getElem!_val_drop, hsv, List.map_drop]
    rfl

/-- One obligation step of `remove_prefix`. -/
private def gObl (len : Std.Usize) (mo : MatchObligation) : Result MatchObligation := do
  let dp ← dropPos len mo.position
  ok { mo with position := dp }

/-- What one obligation step does. -/
private def RObl (len : Std.Usize) (mo mo' : MatchObligation) : Prop :=
  mo'.pattern = mo.pattern ∧ toPos mo'.position = (toPos mo.position).drop len.val

private theorem inner_body_eq (len : Std.Usize) :
    ∀ it back, merc_sabre.set_automaton.match_goal.MatchGoal.remove_prefix_loop0_loop0.body
      len it back = PairBody (gObl len) it back := by
  intro it back
  unfold merc_sabre.set_automaton.match_goal.MatchGoal.remove_prefix_loop0_loop0.body PairBody
    gObl dropPos
  fcongr 1
  funext ⟨o, _, _⟩
  cases o <;> (try simp only [Std.bind_assoc, Std.bind_ok]) <;> rfl

/-- One goal step of `remove_prefix`. -/
private def gGoal (len : Std.Usize) (g : MatchGoal) : Result MatchGoal := do
  let dp ← dropPos len g.announcement.position
  let r ← merc_sabre.set_automaton.match_goal.MatchGoal.remove_prefix_loop0_loop0
    { slice := g.obligations.slice } (fun im1 => im1) len
  ok { obligations := { slice := (r.2 r.1).slice },
       announcement := { g.announcement with position := dp } }

/-- What one goal step does. -/
private def RGoal (len : Std.Usize) (g g' : MatchGoal) : Prop :=
  g'.announcement.rule = g.announcement.rule ∧
  g'.announcement.symbols_seen = g.announcement.symbols_seen ∧
  toPos g'.announcement.position = (toPos g.announcement.position).drop len.val ∧
  List.Forall₂ (RObl len) g.obligations.val g'.obligations.val

private theorem outer_body_eq (len : Std.Usize) :
    ∀ it back, merc_sabre.set_automaton.match_goal.MatchGoal.remove_prefix_loop0.body
      len it back = core.slice.iter.IterMut.updateBody (gGoal len) it back := by
  intro it back
  unfold merc_sabre.set_automaton.match_goal.MatchGoal.remove_prefix_loop0.body
    core.slice.iter.IterMut.updateBody gGoal dropPos
  fcongr 1
  funext ⟨o, _, _⟩
  cases o <;> (try simp only [Std.bind_assoc, Std.bind_ok, Std.lift, alloc.vec.Vec.deref_mut,
    core.slice.Slice.iter_mut]) <;> rfl

private theorem mem_goalPositions_ann {gs : List MatchGoal} {g : MatchGoal} (h : g ∈ gs) :
    toPos g.announcement.position ∈ goalPositions gs := by
  simp only [goalPositions, List.mem_toFinset, List.mem_flatMap]
  exact ⟨g, h, List.mem_cons_self⟩

private theorem mem_goalPositions_obl {gs : List MatchGoal} {g : MatchGoal} (h : g ∈ gs)
    {mo : MatchObligation} (hmo : mo ∈ g.obligations.val) :
    toPos mo.position ∈ goalPositions gs := by
  simp only [goalPositions, List.mem_toFinset, List.mem_flatMap]
  exact ⟨g, h, List.mem_cons_of_mem _ (List.mem_map_of_mem hmo)⟩

private theorem forall₂_map_eq {α γ : Type} {R : α → α → Prop} {F : α → γ} {G : α → γ}
    {l l' : List α} (h : List.Forall₂ R l l') (hR : ∀ x y, R x y → F y = G x) :
    l'.map F = l.map G := by
  induction h with
  | nil => rfl
  | cons hxy _ ih => simp [hR _ _ hxy, ih]

private theorem gGoal_spec (len : Std.Usize) (g : MatchGoal) (hb : GoalBounded g)
    (hl : ∀ p ∈ goalPositions [g], len.val ≤ p.length) :
    gGoal len g ⦃ g' => RGoal len g g' ⦄ := by
  obtain ⟨dp, hdp, hdpv⟩ := dropPos_ok len _ hb.1
    (hl _ (mem_goalPositions_ann List.mem_cons_self))
  unfold gGoal merc_sabre.set_automaton.match_goal.MatchGoal.remove_prefix_loop0_loop0
  rw [hdp, Std.bind_ok]
  have hfun : (fun (x : core.slice.iter.IterMut MatchObligation ×
      (core.slice.iter.IterMut MatchObligation → core.slice.iter.IterMut MatchObligation)) =>
      match x with
      | (iter1, back1) =>
        merc_sabre.set_automaton.match_goal.MatchGoal.remove_prefix_loop0_loop0.body len iter1
          back1) = fun p => PairBody (gObl len) p.1 p.2 := by
    funext ⟨a, b⟩; exact inner_body_eq len a b
  rw [hfun]
  apply WP.spec_bind (pair_loop_spec (gObl len) (RObl len) { slice := g.obligations.slice } rfl ?_)
  · intro r hr
    simp only [WP.spec_ok]
    exact ⟨rfl, rfl, hdpv, hr⟩
  · intro mo hmo
    obtain ⟨dp', hdp', hdpv'⟩ := dropPos_ok len _ (hb.2 mo hmo)
      (hl _ (mem_goalPositions_obl List.mem_cons_self hmo))
    simp only [gObl, hdp', Std.bind_ok, WP.spec_ok]
    exact ⟨rfl, hdpv'⟩

theorem remove_prefix_spec : RemovePrefixSpec := by
  intro goals n hb hn
  apply exists_ok_of_spec
  have hdef : merc_sabre.set_automaton.match_goal.MatchGoal.remove_prefix goals n =
      (do
        let back ← merc_sabre.set_automaton.match_goal.MatchGoal.remove_prefix_loop0
          { slice := goals.slice } (fun im => im) n
        ok ({ slice := back.slice } : alloc.vec.Vec MatchGoal)) := by
    unfold merc_sabre.set_automaton.match_goal.MatchGoal.remove_prefix
    simp only [Std.lift, Std.bind_ok, alloc.vec.Vec.deref_mut, core.slice.Slice.iter_mut]
    rfl
  rw [hdef]
  unfold merc_sabre.set_automaton.match_goal.MatchGoal.remove_prefix_loop0
  have hfun : (fun (x : core.slice.iter.IterMut MatchGoal ×
      (core.slice.iter.IterMut MatchGoal → core.slice.iter.IterMut MatchGoal)) =>
      match x with
      | (iter1, back1) =>
        merc_sabre.set_automaton.match_goal.MatchGoal.remove_prefix_loop0.body n iter1 back1) =
      fun p => core.slice.iter.IterMut.updateBody (gGoal n) p.1 p.2 := by
    funext ⟨a, b⟩; exact outer_body_eq n a b
  rw [hfun]
  apply WP.spec_bind (update_loop_spec (gGoal n) (RGoal n) { slice := goals.slice } rfl ?_)
  · intro r hr
    simp only [WP.spec_ok]
    refine (forall₂_map_eq hr fun g g' h => ?_).trans rfl
    obtain ⟨h1, h2, h3, h4⟩ := h
    simp only [h1, h2, h3]
    congr 3
    exact forall₂_map_eq h4 fun mo mo' ⟨e1, e2⟩ => by simp [e1, e2]
  · intro g hg
    apply gGoal_spec n g (hb g hg)
    intro p hp
    apply hn
    simp only [goalPositions, List.mem_toFinset, List.mem_flatMap, List.flatMap_singleton,
      List.mem_singleton, exists_eq_left] at hp ⊢
    exact ⟨g, hg, hp⟩

/-! ### `gcp` -/

section Gcp

open Position

/-- The invariant of `greatest_common_prefix`: `P0.take k` is the greatest common prefix of `P0` and
the positions `S` seen so far. -/
private def GcpInv (P0 : Position) (k : ℕ) (S : List Position) : Prop :=
  k ≤ P0.length ∧ (∀ q ∈ S, P0.take k <+: q) ∧
    ∀ c, c <+: P0 → (∀ q ∈ S, c <+: q) → c.length ≤ k

private theorem GcpInv.mono {P0 : Position} {k : ℕ} {S S' : List Position} (h : GcpInv P0 k S)
    (hS : ∀ q, q ∈ S ↔ q ∈ S') : GcpInv P0 k S' :=
  ⟨h.1, fun q hq => h.2.1 q ((hS q).2 hq), fun c hc hq => h.2.2 c hc fun q h' => hq q ((hS q).1 h')⟩

/-- One step: comparing with `q` on the first `min k |q|` indices. -/
private theorem GcpInv.step {P0 : Position} {k : ℕ} {S : List Position} (h : GcpInv P0 k S)
    (q : Position) :
    GcpInv P0 (lcp (P0.take (min k q.length)) (q.take (min k q.length))).length (S ++ [q]) := by
  obtain ⟨hk, hpre, hmax⟩ := h
  set m := min k q.length with hm
  set L := lcp (P0.take m) (q.take m) with hL
  have hL1 : L <+: P0.take m := lcp_prefix_left' _ _
  have hL2 : L <+: q.take m := lcp_prefix_right' _ _
  have hLP : L <+: P0 := hL1.trans (List.take_prefix m P0)
  have hLm : L.length ≤ m := by
    have := hL1.length_le; simp only [List.length_take] at this; omega
  have hLeq : P0.take L.length = L := (List.prefix_iff_eq_take.1 hLP).symm
  refine ⟨by omega, fun r hr => ?_, fun c hc hall => ?_⟩
  · rw [hLeq]
    rcases List.mem_append.1 hr with hr | hr
    · have hk' : P0.take k <+: P0 := List.take_prefix k P0
      have : L <+: P0.take k :=
        List.prefix_of_prefix_length_le hLP hk' (by simp only [List.length_take]; omega)
      exact this.trans (hpre r hr)
    · rw [List.mem_singleton.1 hr]
      exact hL2.trans (List.take_prefix m q)
  · have hck : c.length ≤ k := hmax c hc fun r hr => hall r (List.mem_append_left _ hr)
    have hcq : c <+: q := hall q (List.mem_append_right _ (List.mem_singleton_self q))
    have hcm : c.length ≤ m := by have := hcq.length_le; omega
    have h1 : c <+: P0.take m :=
      List.prefix_of_prefix_length_le hc (List.take_prefix m P0)
        (by simp only [List.length_take]; omega)
    have h2 : c <+: q.take m :=
      List.prefix_of_prefix_length_le hcq (List.take_prefix m q)
        (by simp only [List.length_take]; omega)
    exact (prefix_lcp' h1 h2).length_le

/-- At the end: with `P0 ∈ P` and the invariant over a list with the members of `P`, the result is
`gcp P`. -/
private theorem GcpInv.gcp_eq {P0 : Position} {k : ℕ} {S : List Position} {P : Finset Position}
    (h : GcpInv P0 k S) (hS : ∀ q, q ∈ S ↔ q ∈ P) (hP0 : P0 ∈ P) : P0.take k = gcp P := by
  obtain ⟨hk, hpre, hmax⟩ := h
  obtain ⟨hg1, hg2⟩ := gcp_spec hP0
  have lower : P0.take k <+: gcp P := hg2 _ fun q hq => hpre q ((hS q).2 hq)
  have upper : (gcp P).length ≤ k :=
    hmax _ (hg1 P0 hP0) fun q hq => hg1 q ((hS q).1 hq)
  exact lower.eq_of_length_le (by simp only [List.length_take]; omega)

end Gcp

/-! ### `greatest_common_prefix` -/

/-- The comparison of `prefix` with one position in `greatest_common_prefix`. -/
private def stepCode (pre p : DataPosition) (k : Std.Usize) : Result Std.Usize := do
  let i ← merc_sabre.utilities.data_position.DataPosition.len p
  let compare_length ← core.cmp.min core.cmp.OrdUsize k i
  let s ← merc_sabre.utilities.data_position.DataPosition.indices pre
  let s1 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.Usize) s
    { start := 0#usize, «end» := compare_length }
  let s2 ← merc_sabre.utilities.data_position.DataPosition.indices p
  let s3 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.Usize) s2
    { start := 0#usize, «end» := compare_length }
  merc_sabre.set_automaton.match_goal.MatchGoal.common_prefix_length s1 s3


private theorem stepCode_ok (pre p : DataPosition) (k : Std.Usize) (hbP : Bounded pre) (hbp : Bounded p)
    (hk : k.val ≤ (toPos pre).length) :
    ∃ k', stepCode pre p k = ok k' ∧ k'.val = (Position.lcp
      ((toPos pre).take (min k.val (toPos p).length))
      ((toPos p).take (min k.val (toPos p).length))).length := by
  obtain ⟨i, hi, hiv⟩ := len_ok p hbp
  obtain ⟨s, hs, hsv⟩ := indices_ok pre hbP
  obtain ⟨s2, hs2, hs2v⟩ := indices_ok p hbp
  have hmin : core.cmp.min core.cmp.OrdUsize k i = ok (core.cmp.impls.OrdUsize.min k i) := rfl
  have hmv : (core.cmp.impls.OrdUsize.min k i).val = min k.val i.val := by simp
  have hlP : (toPos pre).length = s.val.length := by simp [toPos_eq, hsv]
  have hlp : (toPos p).length = s2.val.length := by simp [toPos_eq, hs2v]
  have hiv' : i.val = (toPos p).length := by simp [toPos_eq, hiv]
  have hc1 : 0#usize ≤ core.cmp.impls.OrdUsize.min k i := by scalar_tac
  have hc2 : (core.cmp.impls.OrdUsize.min k i).val ≤ s.length := by
    simp only [Slice.length]; omega
  have hc3 : (core.cmp.impls.OrdUsize.min k i).val ≤ s2.length := by
    simp only [Slice.length]; omega
  simp only [stepCode, hi, hs, hs2, hmin, Std.bind_ok, Slice.index_SliceIndexRangeUsizeSliceInst,
    core.slice.index.SliceIndexRangeUsizeSlice.index, hc1, hc2, hc3, and_self, ite_true]
  obtain ⟨n, hn, hnv⟩ := common_prefix_length_spec
    (Slice.from (s.val.slice (0#usize).val (core.cmp.impls.OrdUsize.min k i).val) (by scalar_tac))
    (Slice.from (s2.val.slice (0#usize).val (core.cmp.impls.OrdUsize.min k i).val) (by scalar_tac))
  refine ⟨n, hn, ?_⟩
  rw [hnv, Slice.from_val, Slice.from_val]
  have e0 : (0#usize).val = 0 := by simp
  rw [e0, List.slice_zero_j, List.slice_zero_j, hmv, hiv', List.map_take, List.map_take, hsv,
    hs2v]
  rfl

/-- The announcement and obligation positions of a list of goals, in order. -/
private def allPos (gs : List MatchGoal) : List Position :=
  gs.flatMap fun g => toPos g.announcement.position :: g.obligations.val.map (toPos ·.position)

/-- One goal of the outer loop of `greatest_common_prefix`. -/
private def gGcp (pre : DataPosition) (g : MatchGoal) (k : Std.Usize) : Result Std.Usize := do
  let k1 ← stepCode pre g.announcement.position k
  let it2 ← core.slice.Slice.iter (alloc.vec.Vec.deref g.obligations)
  merc_sabre.set_automaton.match_goal.MatchGoal.greatest_common_prefix_loop0_loop0 it2 pre k1

private theorem gcp_inner_body_eq (pre : DataPosition) :
    ∀ it k, merc_sabre.set_automaton.match_goal.MatchGoal.greatest_common_prefix_loop0_loop0.body
      pre it k = FoldBody (fun mo k => stepCode pre mo.position k) it k := by
  intro it k
  unfold merc_sabre.set_automaton.match_goal.MatchGoal.greatest_common_prefix_loop0_loop0.body
    FoldBody stepCode
  fcongr 1
  funext ⟨o, _⟩
  cases o <;> (try simp only [Std.bind_assoc, Std.bind_ok]) <;> rfl

private theorem gcp_outer_body_eq (pre : DataPosition) :
    ∀ it k, merc_sabre.set_automaton.match_goal.MatchGoal.greatest_common_prefix_loop0.body
      pre it k = FoldBody (gGcp pre) it k := by
  intro it k
  unfold merc_sabre.set_automaton.match_goal.MatchGoal.greatest_common_prefix_loop0.body
    FoldBody gGcp stepCode
  fcongr 1
  funext ⟨o, _⟩
  cases o <;> (try simp only [Std.bind_assoc, Std.bind_ok]) <;> rfl

private theorem stepCode_spec (pre p : DataPosition) (hbP : Bounded pre) (hbp : Bounded p)
    {S : List Position} {k : Std.Usize} (h : GcpInv (toPos pre) k.val S) :
    stepCode pre p k ⦃ k' => GcpInv (toPos pre) k'.val (S ++ [toPos p]) ⦄ := by
  obtain ⟨k', hk', hkv⟩ := stepCode_ok pre p k hbP hbp h.1
  rw [hk', WP.spec_ok, hkv]
  exact h.step _

private theorem gGcp_spec (pre : DataPosition) (hbP : Bounded pre) (g : MatchGoal) (hb : GoalBounded g)
    {S : List Position} {k : Std.Usize} (h : GcpInv (toPos pre) k.val S) :
    gGcp pre g k ⦃ k' => GcpInv (toPos pre) k'.val
      (S ++ (toPos g.announcement.position :: g.obligations.val.map (toPos ·.position))) ⦄ := by
  unfold gGcp
  apply WP.spec_bind (stepCode_spec pre _ hbP hb.1 h)
  intro k1 hk1
  simp only [core.slice.Slice.iter, Std.bind_ok]
  unfold merc_sabre.set_automaton.match_goal.MatchGoal.greatest_common_prefix_loop0_loop0
  have hfun : (fun (x : core.slice.iter.Iter MatchObligation × Std.Usize) =>
      match x with
      | (iter1, gcp_length1) =>
        merc_sabre.set_automaton.match_goal.MatchGoal.greatest_common_prefix_loop0_loop0.body pre
          iter1 gcp_length1) = fun p => FoldBody (fun mo k => stepCode pre mo.position k) p.1 p.2 := by
    funext ⟨a, b⟩; exact gcp_inner_body_eq pre a b
  rw [hfun]
  have hd : alloc.vec.Vec.deref g.obligations = g.obligations.slice := by
    unfold alloc.vec.Vec.deref; exact Slice.val_from g.obligations.slice _
  rw [hd]
  have := fold_loop_spec (fun (mo : MatchObligation) k => stepCode pre mo.position k)
    (fun (l : List MatchObligation) (k' : Std.Usize) => GcpInv (toPos pre) k'.val
      (S ++ (toPos g.announcement.position :: l.map (toPos ·.position))))
    ⟨g.obligations.slice, 0⟩ rfl k1 (by simpa using hk1) ?_
  · exact this
  intro j hj u hu
  have hj' : j < g.obligations.val.length := hj
  have hmem : g.obligations.val[j] ∈ g.obligations.val := List.getElem_mem hj'
  apply WP.spec_mono (stepCode_spec pre _ hbP (hb.2 _ hmem) hu)
  intro k' hk'
  refine hk'.mono fun q => ?_
  show _ ↔ q ∈ S ++ (toPos g.announcement.position ::
    (g.obligations.val.take (j + 1)).map (toPos ·.position))
  rw [List.take_succ_eq_append_getElem hj']
  simp only [List.mem_append, List.mem_cons, List.map_append, List.map_cons, List.map_nil,
    List.mem_singleton]
  tauto

theorem greatest_common_prefix_spec : GreatestCommonPrefixSpec := by
  intro goals hne hb
  obtain ⟨first, rest, hgl⟩ := List.exists_cons_of_ne_nil hne
  have hfm : first ∈ goals.val := by rw [hgl]; exact List.mem_cons_self
  have hbP : Bounded first.announcement.position := (hb first hfm).1
  obtain ⟨k0, hk0, hk0v⟩ := len_ok _ hbP
  apply exists_ok_of_spec
  unfold merc_sabre.set_automaton.match_goal.MatchGoal.greatest_common_prefix
  have hlen : (goals.length = 0) = False := by
    simp only [Slice.length, hgl, List.length_cons]; simp
  have hfirst : Slice.index_usize goals 0#usize = ok first := by
    simp [Slice.index_usize, hgl]
  simp only [core.slice.Slice.is_empty, hlen, decide_false, Std.bind_ok, Bool.false_eq_true,
    ite_false, hfirst, hk0,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
  unfold merc_sabre.set_automaton.match_goal.MatchGoal.greatest_common_prefix_loop0
  have hfun : (fun (x : core.slice.iter.Iter MatchGoal × Std.Usize) =>
      match x with
      | (iter1, gcp_length1) =>
        merc_sabre.set_automaton.match_goal.MatchGoal.greatest_common_prefix_loop0.body
          first.announcement.position iter1 gcp_length1) =
      fun p => FoldBody (gGcp first.announcement.position) p.1 p.2 := by
    funext ⟨a, b⟩; exact gcp_outer_body_eq _ a b
  rw [hfun]
  have h0 : GcpInv (toPos first.announcement.position) k0.val [] :=
    ⟨by simp [toPos_eq, hk0v], by simp, fun c hc _ => by
      have := hc.length_le; simpa [toPos_eq, hk0v] using this⟩
  apply WP.spec_bind (fold_loop_spec (gGcp first.announcement.position)
    (fun l k => GcpInv (toPos first.announcement.position) k.val (allPos l)) ⟨goals, 0⟩ rfl k0 h0 ?_)
  · intro k hk
    obtain ⟨s, hs, hsv⟩ := indices_ok _ hbP
    have hks : k.val ≤ s.length := by
      have := hk.1; simp only [Slice.length, hsv]; simpa [toPos_eq] using this
    obtain ⟨v, hv, hvl⟩ := smallvec.SmallVec.from_usize_spec
      (ArrayT4.Insts.SmallvecArray Std.Usize)
      (Slice.from (s.val.slice (0#usize).val k.val) (by scalar_tac))
    have hc1 : 0#usize ≤ k := by scalar_tac
    simp only [hs, Std.bind_ok, Slice.index_SliceIndexRangeUsizeSliceInst,
      core.slice.index.SliceIndexRangeUsizeSlice.index, hc1, hks, and_self, ite_true,
      merc_sabre.utilities.data_position.DataPosition.new,
      merc_sabre.utilities.position.ExplicitPosition.new, hv, WP.spec_ok]
    have e : toPos { indices := v } = (toPos first.announcement.position).take k.val := by
      have e0 : (0#usize).val = 0 := by simp
      simp only [toPos, hvl, Slice.from_val, e0, List.slice_zero_j, List.map_take]
      rw [hsv]; rfl
    rw [e]
    exact hk.gcp_eq (fun q => List.mem_toFinset.symm) (mem_goalPositions_ann hfm)
  · intro j hj u hu
    apply WP.spec_mono (gGcp_spec _ hbP _ (hb _ (List.getElem_mem hj)) hu)
    intro k' hk'
    refine hk'.mono fun q => ?_
    have hj' : j < goals.val.length := hj
    show _ ↔ q ∈ allPos (goals.val.take (j + 1))
    rw [List.take_succ_eq_append_getElem hj']
    simp only [allPos, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_append]

end MercVerified.Sabre.Proofs
