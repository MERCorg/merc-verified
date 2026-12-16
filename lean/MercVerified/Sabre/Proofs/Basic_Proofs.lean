module

public import MercVerified.Sabre.SetAutomatonStep
public import Aeneas.Std.WP

@[expose] public section

noncomputable section

/-!
# Helpers for the proofs about the set automaton step

`Result` facts and the `SmallVec`-backed positions read as lists.

Machine-generated; may be freely edited or regenerated (see AGENTS.md).
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open MercLib.SetAutomaton
open verified
open MercVerified.Sabre

namespace MercVerified.Sabre.Proofs

theorem exists_ok_of_spec {α : Type} {m : Result α} {p : α → Prop} (h : WP.spec m p) :
    ∃ v, m = ok v ∧ p v := by
  -- The pattern of `br_loop_spec` (`MercVerified/Reduction/Proofs/BranchingSignature_Proofs.lean`).
  obtain ⟨r, hr, h⟩ : ∃ r, m = r ∧ WP.spec r p := ⟨_, rfl, h⟩
  cases r <;> simp only [WP.spec_ok, WP.spec_vis, WP.spec_div] at h
  exact ⟨_, hr, h⟩

/-- The indices of a position, as the `SmallVec` model sees them. -/
def idx (p : DataPosition) : List Usize :=
  smallvec.SmallVec.toList (merc_sabre.utilities.position.ExplicitPosition.indices p)

theorem len_ok (p : DataPosition) (hb : Bounded p) :
    ∃ l, merc_sabre.utilities.data_position.DataPosition.len p = ok l ∧ l.val = (idx p).length := by
  obtain ⟨l, h, hv⟩ := smallvec.SmallVec.len_spec _ _ (le_of_lt hb)
  exact ⟨l, by simpa [merc_sabre.utilities.data_position.DataPosition.len,
    merc_sabre.utilities.position.ExplicitPosition.len] using h, hv⟩

theorem indices_ok (p : DataPosition) (hb : Bounded p) :
    ∃ s, merc_sabre.utilities.data_position.DataPosition.indices p = ok s ∧ s.val = idx p := by
  obtain ⟨s, h, hv⟩ := smallvec.SmallVec.deref_spec _ _ (le_of_lt hb)
  exact ⟨s, by simpa [merc_sabre.utilities.data_position.DataPosition.indices,
    merc_sabre.utilities.position.ExplicitPosition.impl.indices] using h, hv⟩

theorem toPos_eq (p : DataPosition) : toPos p = (idx p).map (·.val) := rfl

theorem length_toPos (p : DataPosition) : (toPos p).length = (idx p).length := by
  simp [toPos_eq]

theorem toPos_inj {p q : DataPosition} : toPos p = toPos q ↔ idx p = idx q := by
  constructor
  · intro h
    have hi : Function.Injective (fun x : Std.Usize => x.val) :=
      fun a b e => UScalar.eq_of_val_eq e
    exact List.map_injective_iff.2 hi h
  · intro h; simp [toPos_eq, h]

/-- `==` on positions compares their indices. -/
theorem pos_eq_ok (p q : DataPosition) :
    merc_sabre.utilities.data_position.DataPosition.Insts.CoreCmpPartialEqDataPosition.eq p q =
      ok (decide (toPos p = toPos q)) := by
  simp only [merc_sabre.utilities.data_position.DataPosition.Insts.CoreCmpPartialEqDataPosition.eq,
    merc_sabre.utilities.position.ExplicitPosition.Insts.CoreCmpPartialEqExplicitPosition.eq,
    smallvec.SmallVec.partialEq_usize_spec, toPos_inj]
  rfl

/-- `DataPosition::clone` copies the indices. -/
theorem pos_clone_ok (p : DataPosition) :
    ∃ p', merc_sabre.utilities.data_position.DataPosition.Insts.CoreCloneClone.clone p = ok p' ∧
      idx p' = idx p := by
  obtain ⟨v, hv, hvl⟩ := smallvec.SmallVec.clone_usize_spec (ArrayT4.Insts.SmallvecArray Std.Usize)
    (merc_sabre.utilities.position.ExplicitPosition.indices p)
  exact ⟨{ indices := v }, by
    simp [merc_sabre.utilities.data_position.DataPosition.Insts.CoreCloneClone.clone,
      merc_sabre.utilities.position.ExplicitPosition.Insts.CoreCloneClone.clone, hv], hvl⟩

/-- `DataPosition::push` appends an index. -/
theorem pos_push_ok (p : DataPosition) (i : Std.Usize) (h : (idx p).length < Std.Usize.max) :
    ∃ p', merc_sabre.utilities.data_position.DataPosition.push p i = ok p' ∧
      idx p' = idx p ++ [i] := by
  obtain ⟨v, hv, hvl⟩ := smallvec.SmallVec.push_spec (ArrayT4.Insts.SmallvecArray Std.Usize)
    (merc_sabre.utilities.position.ExplicitPosition.indices p) i h
  exact ⟨{ indices := v }, by
    simp [merc_sabre.utilities.data_position.DataPosition.push,
      merc_sabre.utilities.position.ExplicitPosition.push, hv], hvl⟩

theorem spec_of_ok {α : Type} {m : Result α} {v : α} {p : α → Prop} (h : m = ok v) (hp : p v) :
    WP.spec m p := by
  rw [h, WP.spec_ok]; exact hp

/-! ### Greatest common prefixes -/

section Gcp

open Position

theorem lcp_prefix_left' : ∀ p q : Position, lcp p q <+: p
  | a :: p, b :: q => by
    simp only [lcp]; split
    · exact (List.cons_prefix_cons.2 ⟨rfl, lcp_prefix_left' p q⟩)
    · exact List.nil_prefix
  | [], _ => by simp [lcp]
  | _ :: _, [] => by simp [lcp]

theorem lcp_prefix_right' : ∀ p q : Position, lcp p q <+: q
  | a :: p, b :: q => by
    simp only [lcp]; split
    · rename_i h; subst h; exact (List.cons_prefix_cons.2 ⟨rfl, lcp_prefix_right' p q⟩)
    · exact List.nil_prefix
  | [], _ => by simp [lcp]
  | _ :: _, [] => by simp [lcp]

theorem prefix_lcp' : ∀ {c p q : Position}, c <+: p → c <+: q → c <+: lcp p q
  | [], _, _, _, _ => List.nil_prefix
  | a :: c, [], _, h, _ => by simp at h
  | a :: c, _ :: _, [], _, h => by simp at h
  | a :: c, x :: p, y :: q, h1, h2 => by
    obtain ⟨e1, h1'⟩ := List.cons_prefix_cons.1 h1
    obtain ⟨e2, h2'⟩ := List.cons_prefix_cons.1 h2
    subst e1; subst e2
    simp only [lcp, ite_true]
    exact List.cons_prefix_cons.2 ⟨rfl, prefix_lcp' h1' h2'⟩

theorem foldl_lcp_prefix' : ∀ (l : List Position) (p : Position),
    l.foldl lcp p <+: p ∧ ∀ q ∈ l, l.foldl lcp p <+: q
  | [], p => by simp
  | a :: l, p => by
    obtain ⟨h1, h2⟩ := foldl_lcp_prefix' l (lcp p a)
    refine ⟨by simpa using h1.trans (lcp_prefix_left' p a), fun q hq => ?_⟩
    rcases List.mem_cons.1 hq with rfl | hq
    · exact by simpa using h1.trans (lcp_prefix_right' p q)
    · exact by simpa using h2 q hq

theorem prefix_foldl_lcp' : ∀ (l : List Position) (p c : Position),
    c <+: p → (∀ q ∈ l, c <+: q) → c <+: l.foldl lcp p
  | [], _, _, h, _ => by simpa using h
  | a :: l, p, c, h, hl => by
    simpa using prefix_foldl_lcp' l (lcp p a) c
      (prefix_lcp' h (hl a (List.mem_cons_self))) fun q hq => hl q (List.mem_cons_of_mem _ hq)

/-- `gcp P` of a non-empty set is a common prefix of `P`, and every common prefix is a prefix of
it. -/
theorem gcp_spec {P : Finset Position} {p0 : Position} (hp0 : p0 ∈ P) :
    (∀ q ∈ P, gcp P <+: q) ∧ ∀ c, (∀ q ∈ P, c <+: q) → c <+: gcp P := by
  unfold gcp
  split
  next hl =>
    have : p0 ∈ ([] : List Position) := by rw [← hl, Finset.mem_sort]; exact hp0
    simp at this
  next p ps hl =>
    have hps : ∀ q, q ∈ p :: ps ↔ q ∈ P := fun q => by rw [← hl, Finset.mem_sort]
    obtain ⟨h1, h2⟩ := foldl_lcp_prefix' ps p
    refine ⟨fun q hq => ?_, fun c hc => ?_⟩
    · rcases List.mem_cons.1 ((hps q).2 hq) with rfl | h
      · exact h1
      · exact h2 q h
    · exact prefix_foldl_lcp' ps p c (hc p ((hps p).1 List.mem_cons_self))
        fun q hq => hc q ((hps q).1 (List.mem_cons_of_mem _ hq))

theorem prefix_antisymm {p q : Position} (h1 : p <+: q) (h2 : q <+: p) : p = q :=
  h1.eq_of_length (Nat.le_antisymm h1.length_le h2.length_le)

/-- `gcp P` is the greatest common prefix of a non-empty `P`. -/
theorem gcp_eq_of {P : Finset Position} {p0 c : Position} (hp0 : p0 ∈ P) (h1 : ∀ q ∈ P, c <+: q)
    (h2 : ∀ d, (∀ q ∈ P, d <+: q) → d <+: c) : gcp P = c :=
  prefix_antisymm (h2 _ (gcp_spec hp0).1) ((gcp_spec hp0).2 c h1)

end Gcp

end MercVerified.Sabre.Proofs
