module

public import MercVerified.Sabre.Proofs.Derivative_Proofs
public import MercVerified.Sabre.Proofs.Positions_Proofs
import all MercVerified.Sabre.Proofs.Basic_Proofs
import all Aeneas.Std.Alloc.Vec
import all Aeneas.Std.Slice
import all MercVerified.Code.Funs

@[expose] public section

noncomputable section

/-!
# merc's `partition` of the match goals

`MatchGoal::partition` groups the goals of the derivative into the classes of `AnnCmp`, the goals
announced at comparable positions (`partition_ok`). `partition_by_position` sorts the
announcement positions lexicographically and groups each position with the positions after it
that extend it (`grp`); in a sorted list these groups are the classes (`grp_sep`).

The statements are drafts that have not been through the `spec-review` skill.

Machine-generated; may be freely edited or regenerated (see AGENTS.md).
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open MercLib.SetAutomaton
open verified
open MercVerified.Sabre

namespace MercVerified.Sabre.Proofs

section Generic

variable {F : Type} [DecidableEq F]

/-! ### Classes of a relation

Copies of private lemmas of `MercLib/Theory/Rewriting/Proofs/SetAutomatonBase_Proofs.lean`. -/

section Classes

variable {Q : Goal F → Goal F → Prop} [DecidableRel Q]

/-- The goals reachable from `a` by `Q`-steps inside `X`. -/
def Rch (Q : Goal F → Goal F → Prop) (X : State F) (a h : Goal F) : Prop :=
  Relation.ReflTransGen (fun u v => Q u v ∧ v ∈ X) a h

def clStep (Q : Goal F → Goal F → Prop) [DecidableRel Q] (X K : State F) : State F :=
  K ∪ X.filter fun h => ∃ k ∈ K, Q k h

def clIt (Q : Goal F → Goal F → Prop) [DecidableRel Q] (X : State F) (g : Goal F) :
    ℕ → State F
  | 0 => {g}
  | n + 1 => clStep Q X (clIt Q X g n)

omit [DecidableEq F] in
theorem foldl_eq_clIt [DecidableEq F] (X : State F) (g : Goal F) (n : ℕ) :
    (List.range n).foldl (fun K _ => K ∪ X.filter fun h => ∃ k ∈ K, Q k h) {g} =
      clIt Q X g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, ih]
    rfl

theorem clIt_subset {X : State F} {g : Goal F} (hg : g ∈ X) : ∀ n, clIt Q X g n ⊆ X
  | 0 => by simpa [clIt] using hg
  | n + 1 => fun h hh => by
    rcases Finset.mem_union.1 hh with h1 | h1
    · exact clIt_subset hg n h1
    · exact (Finset.mem_filter.1 h1).1

theorem clIt_le (X : State F) (g : Goal F) (n : ℕ) : clIt Q X g n ⊆ clIt Q X g (n + 1) :=
  Finset.subset_union_left

theorem clIt_card (X : State F) (g : Goal F) :
    ∀ n, clIt Q X g n = clIt Q X g (n + 1) ∨ n + 1 ≤ (clIt Q X g n).card
  | 0 => Or.inr (by simp [clIt])
  | n + 1 => by
    by_cases he : clIt Q X g (n + 1) = clIt Q X g (n + 1 + 1)
    · exact Or.inl he
    · refine Or.inr ?_
      rcases clIt_card X g n with h | h
      · exact absurd (by
          show clIt Q X g (n + 1) = clStep Q X (clIt Q X g (n + 1)); rw [← h]; exact h) he
      · have hne : clIt Q X g n ≠ clIt Q X g (n + 1) := by
          intro h'
          exact he (by
            show clIt Q X g (n + 1) = clStep Q X (clIt Q X g (n + 1)); rw [← h']; exact h')
        have := Finset.card_lt_card ((clIt_le X g n).ssubset_of_ne hne)
        omega

theorem classOf_eq_it (X : State F) (g : Goal F) : classOfBy Q X g = clIt Q X g X.card :=
  foldl_eq_clIt X g _

theorem self_mem_classOf (X : State F) (g : Goal F) : g ∈ classOfBy Q X g := by
  rw [classOf_eq_it]
  have : ∀ n, g ∈ clIt Q X g n := fun n => by
    induction n with
    | zero => simp [clIt]
    | succ n ih => exact clIt_le X g n ih
  exact this _

theorem classOf_subset {X : State F} {g : Goal F} (hg : g ∈ X) : classOfBy Q X g ⊆ X := by
  rw [classOf_eq_it]; exact clIt_subset hg _

/-- A class is closed under `Q` in `X`. -/
theorem classOf_closed {X : State F} {g k h : Goal F} (hg : g ∈ X)
    (hk : k ∈ classOfBy Q X g) (hh : h ∈ X) (d : Q k h) : h ∈ classOfBy Q X g := by
  rw [classOf_eq_it] at hk ⊢
  have hfix : clIt Q X g X.card = clIt Q X g (X.card + 1) := by
    rcases clIt_card (Q := Q) X g X.card with h' | h'
    · exact h'
    · exact absurd (Finset.card_le_card (clIt_subset (Q := Q) hg X.card)) (by omega)
  rw [hfix]
  exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hh, k, hk, d⟩)

theorem rch_of_mem_it {X : State F} {g : Goal F} :
    ∀ n h, h ∈ clIt Q X g n → Rch Q X g h
  | 0, h, hh => by rw [Finset.mem_singleton.1 hh]; exact .refl
  | n + 1, h, hh => by
    rcases Finset.mem_union.1 hh with h1 | h1
    · exact rch_of_mem_it n h h1
    · obtain ⟨hX, k, hk, d⟩ := Finset.mem_filter.1 h1
      exact (rch_of_mem_it n k hk).tail ⟨d, hX⟩

theorem rch_of_mem {X : State F} {g h : Goal F} (hh : h ∈ classOfBy Q X g) : Rch Q X g h := by
  rw [classOf_eq_it] at hh; exact rch_of_mem_it _ h hh

theorem mem_of_rch {X : State F} {g h : Goal F} (hg : g ∈ X) (r : Rch Q X g h) :
    h ∈ classOfBy Q X g := by
  induction r with
  | refl => exact self_mem_classOf X g
  | tail _ hs ih => exact classOf_closed hg ih hs.2 hs.1

theorem rch_mem_X {X : State F} {g h : Goal F} (hg : g ∈ X) (r : Rch Q X g h) : h ∈ X :=
  classOf_subset hg (mem_of_rch hg r)

theorem rch_symm (hQ : ∀ g h, Q g h → Q h g) {X : State F} {g h : Goal F} (hg : g ∈ X)
    (r : Rch Q X g h) : Rch Q X h g := by
  induction r with
  | refl => exact .refl
  | @tail b c hbc hs ih =>
    exact Relation.ReflTransGen.head ⟨hQ _ _ hs.1, rch_mem_X hg hbc⟩ ih

/-- A member of a class generates the same class. -/
theorem classOf_eq_of_mem (hQ : ∀ g h, Q g h → Q h g) {X : State F} {g h : Goal F}
    (hg : g ∈ X) (hh : h ∈ classOfBy Q X g) : classOfBy Q X h = classOfBy Q X g := by
  have r := rch_of_mem hh
  have hX := rch_mem_X hg r
  ext k
  constructor
  · intro hk; exact mem_of_rch hg (r.trans (rch_of_mem hk))
  · intro hk; exact mem_of_rch hX ((rch_symm hQ hg r).trans (rch_of_mem hk))

omit [DecidableEq F] [DecidableRel Q] in
theorem rch_mono {Q' : Goal F → Goal F → Prop} {X Y : State F} {g h : Goal F} (hg : g ∈ X)
    (hXY : X ⊆ Y) (hQ : ∀ u ∈ X, ∀ v ∈ X, Q u v → Q' u v) (r : Rch Q X g h) :
    Rch Q' Y g h ∧ h ∈ X := by
  induction r with
  | refl => exact ⟨.refl, hg⟩
  | tail _ hs ih => exact ⟨ih.1.tail ⟨hQ _ ih.2 _ hs.2 hs.1, hXY hs.2⟩, hs.2⟩

/-- **The classes are given blocks.** If every element of `X` is in a block, the blocks are
subsets of `X`, each block is reachable from one of its elements, and `Q` leads from a block
only into the same block, then the blocks are the classes of `Q`. -/
theorem classesBy_eq (hQ : ∀ g h, Q g h → Q h g) {X : State F} (B : Finset (State F))
    (hcover : ∀ g ∈ X, ∃ K ∈ B, g ∈ K) (hsub : ∀ K ∈ B, K ⊆ X)
    (hgen : ∀ K ∈ B, ∃ g0 ∈ K, ∀ h ∈ K, Rch Q X g0 h)
    (hsep : ∀ K ∈ B, ∀ u ∈ K, ∀ v ∈ X, Q u v → v ∈ K) :
    classesBy Q X = B := by
  have key : ∀ K ∈ B, ∀ g ∈ K, classOfBy Q X g = K := by
    intro K hK g hg
    obtain ⟨g0, hg0, hall⟩ := hgen K hK
    have hg0X := hsub K hK hg0
    have e0 : classOfBy Q X g0 = K := by
      ext h
      constructor
      · intro hh
        have r := rch_of_mem hh
        clear hh
        induction r with
        | refl => exact hg0
        | tail _ hs ih => exact hsep K hK _ ih _ hs.2 hs.1
      · intro hh
        exact mem_of_rch hg0X (hall h hh)
    rw [← e0] at hg ⊢
    exact classOf_eq_of_mem hQ hg0X hg
  unfold classesBy
  ext K
  constructor
  · intro hK
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hK
    obtain ⟨K', hK', hgK'⟩ := hcover g hg
    rw [key K' hK' g hgK']
    exact hK'
  · intro hK
    obtain ⟨g0, hg0, -⟩ := hgen K hK
    exact Finset.mem_image.2 ⟨g0, hsub K hK hg0, key K hK g0 hg0⟩

end Classes

/-- Goals announced at comparable positions: merc's `partition` relates them. -/
def AnnCmp (g h : Goal F) : Prop := Comparable g.announcement.pos h.announcement.pos

instance : DecidableRel (AnnCmp (F := F)) := fun _ _ =>
  inferInstanceAs (Decidable (Comparable _ _))


/-! ### The lexicographic order on positions -/

theorem cmp_le_of_prefix : ∀ {p q : Position}, p <+: q → compare p q ≠ .gt
  | [], [], _ => by simp
  | [], _ :: _, _ => by simp [List.compare_nil_cons]
  | _ :: _, [], h => absurd h (by simp)
  | a :: p, b :: q, h => by
    obtain ⟨rfl, h'⟩ := List.cons_prefix_cons.1 h
    have e : compare a a = Ordering.eq := Std.ReflCmp.compare_self
    rw [List.compare_cons_cons, e]
    exact cmp_le_of_prefix h'

theorem cmp_antisymm {p q : Position} (h1 : compare p q ≠ .gt) (h2 : compare q p ≠ .gt) :
    p = q := by
  have e : compare p q = (compare q p).swap := Std.OrientedCmp.eq_swap
  apply Std.LawfulEqCmp.eq_of_compare (cmp := (compare : Position → Position → Ordering))
  rcases h : compare q p with _ | _ | _
  · exact (h1 (by rw [e, h]; rfl)).elim
  · rw [e, h]; rfl
  · exact (h2 h).elim

/-- A position between a position and one of its extensions extends it as well. -/
theorem prefix_of_between : ∀ {f x y : Position}, f <+: x → compare f y ≠ .gt →
    compare y x ≠ .gt → f <+: y
  | [], _, _, _, _, _ => List.nil_prefix
  | _ :: _, [], _, h, _, _ => absurd h (by simp)
  | _ :: _, _ :: _, [], _, h1, _ => (h1 (by simp [List.compare_cons_nil])).elim
  | a :: f, b :: x, c :: y, h, h1, h2 => by
    obtain ⟨rfl, h'⟩ := List.cons_prefix_cons.1 h
    rw [List.compare_cons_cons] at h1 h2
    have hac : compare a c ≠ .gt := fun e => h1 (by rw [e]; rfl)
    have hca : compare c a ≠ .gt := fun e => h2 (by rw [e]; rfl)
    have hc : a = c := by
      simp only [ne_eq, compare_gt_iff_gt, not_lt] at hac hca
      omega
    subst hc
    have e : compare a a = Ordering.eq := Std.ReflCmp.compare_self
    rw [e] at h1 h2
    exact List.cons_prefix_cons.2 ⟨rfl, prefix_of_between h' h1 h2⟩

theorem cmp_of_prefix {a b q : Position} (ha : a <+: q) (hb : b <+: q) : Comparable a b := by
  rcases le_total a.length b.length with h | h
  · exact Or.inl (List.prefix_of_prefix_length_le ha hb h)
  · exact Or.inr (List.prefix_of_prefix_length_le hb ha h)

/-! ### merc's grouping of sorted positions -/

theorem mem_takeWhile_imp' {α : Type} {p : α → Bool} :
    ∀ {l : List α} {x : α}, x ∈ l.takeWhile p → p x = true
  | [], _, h => by simp at h
  | y :: l, x, h => by
    by_cases hy : p y
    · simp only [List.takeWhile_cons, hy, ite_true, List.mem_cons] at h
      rcases h with rfl | h
      · exact hy
      · exact mem_takeWhile_imp' h
    · simp [hy] at h


/-- `partition_by_position`'s grouping of the sorted keys: a key and the keys after it that are
comparable to it, then the groups of the rest. -/
def grp : List (Position × ℕ) → List (List (Position × ℕ))
  | [] => []
  | a :: t => (a :: t.takeWhile fun b => decide (Comparable a.1 b.1)) ::
      grp (t.dropWhile fun b => decide (Comparable a.1 b.1))
termination_by l => l.length
decreasing_by
  have := (List.dropWhile_suffix (l := t) (fun b => decide (Comparable a.1 b.1))).length_le
  simp only [List.length_cons]
  omega

theorem grp_flatten (L : List (Position × ℕ)) : (grp L).flatten = L := by
  induction L using grp.induct with
  | case1 => simp [grp]
  | case2 a t ih =>
    rw [grp, List.flatten_cons, ih, List.cons_append, List.takeWhile_append_dropWhile]

theorem grp_head (L : List (Position × ℕ)) :
    ∀ G ∈ grp L, ∃ a r, G = a :: r ∧ ∀ b ∈ r, Comparable a.1 b.1 := by
  induction L using grp.induct with
  | case1 => simp [grp]
  | case2 a t ih =>
    intro G hG
    rw [grp, List.mem_cons] at hG
    rcases hG with rfl | hG
    · refine ⟨a, _, rfl, fun b hb => ?_⟩
      simpa using mem_takeWhile_imp' hb
    · exact ih G hG

theorem length_grp_le (L : List (Position × ℕ)) : (grp L).length ≤ L.length := by
  induction L using grp.induct with
  | case1 => simp [grp]
  | case2 a t ih =>
    rw [grp, List.length_cons, List.length_cons]
    have := (List.dropWhile_suffix (l := t) (fun b => decide (Comparable a.1 b.1))).length_le
    omega

theorem dropWhile_head {α : Type} (p : α → Bool) :
    ∀ (l : List α) (c : α) (r : List α), l.dropWhile p = c :: r → p c = false
  | [], c, r, h => by simp at h
  | x :: l, c, r, h => by
    by_cases hx : p x
    · simp only [List.dropWhile_cons, hx, ite_true] at h
      exact dropWhile_head p l c r h
    · simp only [List.dropWhile_cons, hx] at h
      simp only [Bool.false_eq_true, ite_false, List.cons.injEq] at h
      rw [← h.1]
      simpa using hx

/-- Keys sorted by their positions. -/
def KSorted (L : List (Position × ℕ)) : Prop := L.Pairwise fun a b => compare a.1 b.1 ≠ .gt

/-- The first group of a sorted list is incomparable to the rest. -/
theorem sep_rest (a : Position × ℕ) (t : List (Position × ℕ)) (hs : KSorted (a :: t)) :
    ∀ x ∈ a :: t.takeWhile (fun b => decide (Comparable a.1 b.1)),
      ∀ y ∈ t.dropWhile (fun b => decide (Comparable a.1 b.1)), ¬ Comparable x.1 y.1 := by
  set P := fun b : Position × ℕ => decide (Comparable a.1 b.1)
  have hs' : KSorted (a :: (t.takeWhile P ++ t.dropWhile P)) := by
    rw [List.takeWhile_append_dropWhile]; exact hs
  unfold KSorted at hs'
  rw [List.pairwise_cons, List.pairwise_append] at hs'
  obtain ⟨ha, -, hrest, -⟩ := hs'
  have haT : ∀ y ∈ t.dropWhile P, compare a.1 y.1 ≠ .gt :=
    fun y hy => ha y (List.mem_append_right _ hy)
  -- no key of the rest extends `a`
  have hA : ∀ y ∈ t.dropWhile P, ¬ a.1 <+: y.1 := by
    intro y hy hay
    rcases hd : t.dropWhile P with _ | ⟨c, r⟩
    · rw [hd] at hy; simp at hy
    · have hc : P c = false := dropWhile_head P t c r hd
      have hc' : ¬ Comparable a.1 c.1 := by simpa [P] using hc
      rw [hd] at hy hrest haT
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hc' (Or.inl hay)
      · have hcy : compare c.1 y.1 ≠ .gt := (List.pairwise_cons.1 hrest).1 y hy
        exact hc' (Or.inl (prefix_of_between hay (haT c List.mem_cons_self) hcy))
  have hB : ∀ y ∈ t.dropWhile P, ¬ y.1 <+: a.1 := by
    intro y hy hya
    have e := cmp_antisymm (haT y hy) (cmp_le_of_prefix hya)
    exact hA y hy (e ▸ List.prefix_refl _)
  have hC : ∀ x ∈ a :: t.takeWhile P, a.1 <+: x.1 := by
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact List.prefix_refl _
    · have hP : Comparable a.1 x.1 := by simpa [P] using mem_takeWhile_imp' hx
      rcases hP with h | h
      · exact h
      · have e := cmp_antisymm (ha x (List.mem_append_left _ hx)) (cmp_le_of_prefix h)
        exact e ▸ List.prefix_refl _
  intro x hx y hy hxy
  rcases hxy with h | h
  · exact hA y hy ((hC x hx).trans h)
  · rcases cmp_of_prefix (hC x hx) h with h' | h'
    · exact hA y hy h'
    · exact hB y hy h'

theorem grp_sep (L : List (Position × ℕ)) (hs : KSorted L) :
    (grp L).Pairwise fun G H => ∀ x ∈ G, ∀ y ∈ H, ¬ Comparable x.1 y.1 := by
  induction L using grp.induct with
  | case1 => simp [grp]
  | case2 a t ih =>
    rw [grp, List.pairwise_cons]
    refine ⟨fun H hH x hx y hy => ?_, ih ?_⟩
    · have hy' : y ∈ (grp (t.dropWhile fun b => decide (Comparable a.1 b.1))).flatten :=
        List.mem_flatten.2 ⟨H, hH, hy⟩
      rw [grp_flatten] at hy'
      exact sep_rest a t hs x hx y hy'
    · exact ((List.pairwise_cons.1 hs).2).sublist (List.dropWhile_suffix _).sublist

/-! ### Total preorders -/

theorem isTotalPreorder_of_transCmp {T : Type} (c : T → T → Ordering) [Std.TransCmp c] :
    Ordering.IsTotalPreorder c :=
  ⟨fun _ _ => Std.OrientedCmp.gt_iff_lt, fun _ _ _ => Std.TransCmp.le_trans⟩

theorem transCmp_of_isTotalPreorder {T : Type} (c : T → T → Ordering)
    (h : Ordering.IsTotalPreorder c) : Std.TransCmp c where
  eq_swap := fun {a b} => by
    have h1 := h.1 a b
    have h2 := h.1 b a
    revert h1 h2
    cases c a b <;> cases c b a <;> decide
  isLE_trans := fun {a b d} => by
    have := h.2 a b d
    revert this
    cases c a b <;> cases c b d <;> cases c a d <;> decide

theorem transCmp_comap {α β : Type} (c : β → β → Ordering) [Std.TransCmp c] (f : α → β) :
    Std.TransCmp (fun a b => c (f a) (f b)) where
  eq_swap := Std.OrientedCmp.eq_swap
  isLE_trans := Std.TransCmp.isLE_trans

theorem isTotalOrder_of {T : Type} (I : core.cmp.Ord T) (c : T → T → Ordering) [Std.TransCmp c]
    (h : ∀ a b, I.cmp a b = ok (c a b)) : core.cmp.Ord.IsTotalOrder I := by
  refine ⟨fun a b => ⟨_, h a b⟩, fun a b => ?_, fun a b d => ?_⟩
  · rw [h, h]
    simp only [ok.injEq]
    exact Std.OrientedCmp.gt_iff_lt
  · rw [h, h, h]
    simp only [ne_eq, ok.injEq]
    exact Std.TransCmp.le_trans

theorem pos_cmp_ok (p q : DataPosition) :
    merc_sabre.utilities.data_position.DataPosition.Insts.CoreCmpOrd.cmp p q =
      ok (compare (toPos p) (toPos q)) := by
  simp only [merc_sabre.utilities.data_position.DataPosition.Insts.CoreCmpOrd.cmp,
    merc_sabre.utilities.position.ExplicitPosition.Insts.CoreCmpOrd.cmp,
    smallvec.SmallVec.cmp_usize_spec, toPos]

/-- The order of the keys `(position, index)` of `partition_by_position`. -/
def keyCmp (a b : DataPosition × Std.Usize) : Ordering :=
  (compare (toPos a.1) (toPos b.1)).then (compare a.2.val b.2.val)

theorem pair_cmp_ok (a b : DataPosition × Std.Usize) :
    (Pair.Insts.CoreCmpOrd merc_sabre.utilities.data_position.DataPosition.Insts.CoreCmpOrd
      core.cmp.OrdUsize).cmp a b = ok (keyCmp a b) := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  show Pair.Insts.CoreCmpOrd.cmp _ _ (a1, a2) (b1, b2) = _
  rw [Pair.Insts.CoreCmpOrd.cmp_spec]
  show (do let o ← merc_sabre.utilities.data_position.DataPosition.Insts.CoreCmpOrd.cmp a1 b1
           if o = Ordering.eq then core.cmp.OrdUsize.cmp a2 b2 else ok o) = _
  rw [pos_cmp_ok, Std.bind_tc_ok]
  unfold keyCmp
  cases compare (toPos a1) (toPos b1) <;> rfl

theorem keyCmp_trans : Std.TransCmp keyCmp :=
  @Std.instTransCmpCompareLex _ _ _
    (transCmp_comap (compare : Position → Position → Ordering) fun x : DataPosition × Std.Usize =>
      toPos x.1)
    (transCmp_comap (compare : ℕ → ℕ → Ordering) fun x : DataPosition × Std.Usize => x.2.val)

theorem pair_total : core.cmp.Ord.IsTotalOrder
    (Pair.Insts.CoreCmpOrd merc_sabre.utilities.data_position.DataPosition.Insts.CoreCmpOrd
      core.cmp.OrdUsize) :=
  @isTotalOrder_of _ _ keyCmp keyCmp_trans pair_cmp_ok

/-- The `lt` of the key order agrees with its `cmp` (Rust's sort calls `lt`). -/
theorem pair_ltAgrees : core.cmp.Ord.LtAgrees
    (Pair.Insts.CoreCmpOrd merc_sabre.utilities.data_position.DataPosition.Insts.CoreCmpOrd
      core.cmp.OrdUsize) :=
  Pair.ltAgrees _ _ (fun a b => ⟨_, pos_cmp_ok a b⟩)
    (fun a b o h => by
      have h' : merc_sabre.utilities.data_position.DataPosition.Insts.CoreCmpOrd.cmp a b = ok o := h
      show merc_sabre.utilities.data_position.DataPosition.Insts.CoreCmpPartialOrdDataPosition.partial_cmp
        a b = _
      rw [merc_sabre.utilities.data_position.DataPosition.Insts.CoreCmpPartialOrdDataPosition.partial_cmp,
        h', Std.bind_ok])
    core.cmp.OrdUsize_partialAgrees

theorem bounded_iff (p : DataPosition) : Bounded p ↔ (toPos p).length < Std.Usize.max := by
  rw [length_toPos]; rfl

theorem uncurry_eq {α β γ : Type} (f : α → β → γ) (p : α × β) :
    Std.uncurry f p = f p.1 p.2 := by
  cases p; simp

theorem slice_index_ok {α : Type} (s : Slice α) (i : Std.Usize) (h : i.val < s.val.length) :
    Slice.index_usize s i = ok s.val[i.val] := eq_ok_of_spec (Slice.index_usize_spec s i h)

theorem slice_len_lt {α : Type} (s : Slice α) (i : Std.Usize) :
    (i < Slice.len s) ↔ i.val < s.val.length := by
  rw [UScalar.lt_equiv]; simp

omit [DecidableEq F] in
theorem posComparable_iff (p q : Position) : Position.Comparable p q ↔ Comparable p q := by
  unfold Position.Comparable Position.Below Comparable
  exact Or.comm

theorem takeWhile_eq_take {α : Type} (p : α → Bool) : ∀ (l : List α) (n : ℕ),
    (∀ x ∈ l.take n, p x = true) → (∀ h : n < l.length, p l[n] = false) →
      l.takeWhile p = l.take n
  | [], n, _, _ => by simp
  | x :: l, 0, _, h2 => by
    have := h2 (by simp)
    simp only [List.getElem_cons_zero] at this
    simp [this]
  | x :: l, n + 1, h1, h2 => by
    have hx : p x = true := h1 x (by simp)
    simp only [List.takeWhile_cons, hx, ite_true, List.take_succ_cons]
    congr 1
    exact takeWhile_eq_take p l n (fun y hy => h1 y (by simp [hy]))
      (fun h => by
        have h3 := h2 (by simp only [List.length_cons]; omega)
        rwa [List.getElem_cons_succ] at h3)

/-- The comparability test of a group, on the keys. -/
def cmpP (a : Position × ℕ) (b : Position × ℕ) : Bool := decide (Comparable a.1 b.1)

theorem grp_cons (a : Position × ℕ) (t : List (Position × ℕ)) :
    grp (a :: t) = ((a :: t).takeWhile (cmpP a)) :: grp ((a :: t).dropWhile (cmpP a)) := by
  unfold cmpP
  have ha : decide (Comparable a.1 a.1) = true := by simp [Comparable]
  rw [grp, List.takeWhile_cons, List.dropWhile_cons]
  simp only [ha, ite_true]

/-! ### `partition_by_position` -/

/-- The key of a pair of `partition_by_position`: the position and the index. -/
def kf (p : DataPosition × Std.Usize) : Position × ℕ := (toPos p.1, p.2.val)

/-- The announcement positions of a list of goals. -/
def annPos (goals : List MatchGoal) : List Position :=
  goals.map fun g => toPos g.announcement.position

/-- The first loop of `partition_by_position` pairs every announcement position with its index. -/
theorem keyed_loop_ok (goals : Slice MatchGoal) :
    ∃ keyed, merc_sabre.set_automaton.match_goal.partition_by_position_loop0 goals
        (alloc.vec.Vec.new (DataPosition × Std.Usize)) 0#usize = ok keyed ∧
      keyed.val.map kf = (annPos goals.val).zipIdx := by
  apply exists_ok_of_spec
  unfold merc_sabre.set_automaton.match_goal.partition_by_position_loop0
  apply loop.spec_decr_nat
    (fun (p : alloc.vec.Vec (DataPosition × Std.Usize) × Std.Usize) =>
      goals.val.length - p.2.val)
    (fun p => p.2.val ≤ goals.val.length ∧
      p.1.val.map kf = (annPos (goals.val.take p.2.val)).zipIdx)
  · rintro ⟨acc, i⟩ ⟨hle, hacc⟩
    dsimp only at hle hacc
    unfold merc_sabre.set_automaton.match_goal.partition_by_position_loop0.body
    have hmax := goals.property
    by_cases h : i.val < goals.val.length
    · obtain ⟨j, hj, hjv⟩ := usize_succ_ok i (by scalar_tac)
      obtain ⟨dp, hdp, hdpv⟩ := pos_clone_ok (goals.val[i.val]).announcement.position
      have hlacc : acc.val.length < Std.Usize.max := by
        have := congrArg List.length hacc
        simp only [List.length_map, List.length_zipIdx, annPos, List.length_take] at this
        omega
      obtain ⟨acc', hacc', haccv⟩ := push_ok acc (dp, i) hlacc
      simp only [(slice_len_lt _ _).2 h, ite_true, slice_index_ok _ _ h, Std.bind_ok, hdp, hacc',
        hj, WP.spec_ok]
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [hjv, haccv, List.map_append, hacc, List.take_succ_eq_append_getElem h]
      simp only [annPos, List.map_append, List.zipIdx_append, List.map_cons, List.map_nil,
        List.zipIdx_cons, List.zipIdx_nil, List.length_map, List.length_take, Nat.min_eq_left hle,
        Nat.zero_add, kf, toPos_eq, hdpv]
    · have h' : ¬ i < Slice.len goals := fun h'' => h ((slice_len_lt _ _).1 h'')
      simp only [h', ite_false, WP.spec_ok]
      rw [show i.val = goals.val.length by omega, List.take_length] at hacc
      exact hacc
  · exact ⟨by simp, by simp [alloc.vec.Vec.new, annPos]⟩

end Generic

/-- What a clone of a goal keeps. -/
def GoalClone (g g' : MatchGoal) : Prop :=
  List.Forall₂ (OblSame) g.obligations.val g'.obligations.val ∧
    absAnn g'.announcement = absAnn g.announcement ∧
    idx g'.announcement.position = idx g.announcement.position ∧
    g'.announcement.rule = g.announcement.rule

theorem absGoal_of_goalClone {g g' : MatchGoal} (h : GoalClone g g') :
    absGoal g' = absGoal g :=
  absGoal_of_clone h.1 h.2.1


/-- A goal of a partition is a clone of the goal whose index its key carries. -/
def KeyClone (goals : List MatchGoal) (g : MatchGoal) (b : Position × ℕ) : Prop :=
  ∃ h : b.2 < goals.length, GoalClone goals[b.2] g

/-- The inner loop of `partition_by_position` collects the group of the key at `first`: the keys
from `first` on that are comparable to it. -/
theorem group_loop_ok (goals : Slice MatchGoal) (keyed : alloc.vec.Vec (DataPosition × Std.Usize))
    (first : Std.Usize) (hfirst : first.val < keyed.val.length)
    (hk : ∀ x ∈ keyed.val, Bounded x.1 ∧ x.2.val < goals.val.length) :
    ∃ k1 gp, merc_sabre.set_automaton.match_goal.partition_by_position_loop1_loop0 goals keyed
        first first (alloc.vec.Vec.new MatchGoal) = ok (k1, gp) ∧
      k1.val = first.val + (((keyed.val.map kf).drop first.val).takeWhile
        (cmpP (kf keyed.val[first.val]))).length ∧
      List.Forall₂ (KeyClone goals.val) gp.val
        (((keyed.val.map kf).drop first.val).takeWhile (cmpP (kf keyed.val[first.val]))) := by
  set a := kf keyed.val[first.val] with ha
  set D := (keyed.val.map kf).drop first.val with hD
  have hDlen : D.length = keyed.val.length - first.val := by simp [hD]
  obtain ⟨⟨k1, gp⟩, hres, hk1, hgp⟩ := exists_ok_of_spec (m :=
    merc_sabre.set_automaton.match_goal.partition_by_position_loop1_loop0 goals keyed
        first first (alloc.vec.Vec.new MatchGoal))
    (p := fun r => r.1.val = first.val + (D.takeWhile (cmpP a)).length ∧
      List.Forall₂ (KeyClone goals.val) r.2.val (D.takeWhile (cmpP a))) (by
    unfold merc_sabre.set_automaton.match_goal.partition_by_position_loop1_loop0
    apply loop.spec_decr_nat
      (fun (p : Std.Usize × alloc.vec.Vec MatchGoal) => keyed.val.length - p.1.val)
      (fun p => first.val ≤ p.1.val ∧ p.1.val ≤ keyed.val.length ∧
        (∀ x ∈ D.take (p.1.val - first.val), cmpP a x = true) ∧
        List.Forall₂ (KeyClone goals.val) p.2.val (D.take (p.1.val - first.val)))
    · rintro ⟨k, acc⟩ ⟨hfk, hkl, hall, hacc⟩
      dsimp only at hfk hkl hall hacc
      unfold merc_sabre.set_automaton.match_goal.partition_by_position_loop1_loop0.body
      have hmax := keyed.property
      have hfirst' := hk _ (List.getElem_mem hfirst)
      by_cases h : k.val < keyed.val.length
      · have hkx := hk _ (List.getElem_mem h)
        obtain ⟨b, hb, hbv⟩ := pos_comparable_spec keyed.val[first.val].1 keyed.val[k.val].1
          hfirst'.1 hkx.1
        have hkD : k.val - first.val < D.length := by rw [hDlen]; omega
        have hDk : D[k.val - first.val]'hkD = kf keyed.val[k.val] := by
          simp only [hD, List.getElem_drop, List.getElem_map]
          congr 2; omega
        simp only [(vec_len_lt _ _).2 h, ite_true, vec_index_ok _ _ hfirst, vec_index_ok _ _ h,
          Std.bind_ok, uncurry_eq, hb]
        by_cases hbt : b = true
        · have hcmp : cmpP a (kf keyed.val[k.val]) = true := by
            have := (posComparable_iff _ _).1 (hbv.1 hbt)
            simpa [cmpP, ha, kf] using this
          obtain ⟨j, hj, hjv⟩ := usize_succ_ok k (by scalar_tac)
          obtain ⟨g', hg', hR, hann, hidx, -, hrule⟩ :=
            goal_clone_ok goals.val[keyed.val[k.val].2.val]
          have hlacc : acc.val.length < Std.Usize.max := by
            have := hacc.length_eq
            simp only [List.length_take, hDlen] at this
            omega
          obtain ⟨acc', hacc', haccv⟩ := push_ok acc g' hlacc
          simp only [hbt, ite_true, slice_index_ok _ _ hkx.2, hg', hacc', hj, Std.bind_ok,
            WP.spec_ok]
          have htake : D.take (j.val - first.val) =
              D.take (k.val - first.val) ++ [kf keyed.val[k.val]] := by
            rw [hjv, show k.val + 1 - first.val = k.val - first.val + 1 by omega,
              List.take_succ_eq_append_getElem (by rw [hDlen]; omega), hDk]
          refine ⟨⟨by omega, by omega, ?_, ?_⟩, by omega⟩
          · rw [htake]
            intro x hx
            rcases List.mem_append.1 hx with hx | hx
            · exact hall x hx
            · rw [List.mem_singleton.1 hx]; exact hcmp
          · rw [htake, haccv]
            exact List.rel_append hacc
              (List.Forall₂.cons ⟨hkx.2, hR, hann, hidx, hrule⟩ List.Forall₂.nil)
        · have hbf : b = false := by simpa using hbt
          simp only [hbf, Bool.false_eq_true, ite_false, WP.spec_ok]
          have hcmp : cmpP a (kf keyed.val[k.val]) = false := by
            have : ¬ Comparable (toPos keyed.val[first.val].1)
                (toPos keyed.val[k.val].1) := fun c => hbt (hbv.2 ((posComparable_iff _ _).2 c))
            simpa [cmpP, ha, kf] using this
          have heq : D.takeWhile (cmpP a) = D.take (k.val - first.val) :=
            takeWhile_eq_take _ D _ hall (fun h' => by rw [hDk]; exact hcmp)
          have hne : first.val < k.val := by
            by_contra hc
            have e : k.val = first.val := by omega
            have : cmpP a (kf keyed.val[k.val]) = true := by
              simp only [cmpP, ha, e]; simp [Comparable]
            rw [hcmp] at this; exact Bool.false_ne_true this
          rw [heq]
          refine ⟨?_, hacc⟩
          simp only [List.length_take, hDlen]
          omega
      · have h' : ¬ k < alloc.vec.Vec.len keyed := fun h'' => h ((vec_len_lt _ _).1 h'')
        simp only [h', ite_false, WP.spec_ok]
        have hk' : k.val = keyed.val.length := by omega
        have heq : D.takeWhile (cmpP a) = D.take (k.val - first.val) :=
          takeWhile_eq_take _ D _ hall (fun h' => by rw [hDlen] at h'; omega)
        rw [heq]
        refine ⟨?_, hacc⟩
        simp only [List.length_take, hDlen]
        omega
    · refine ⟨le_refl _, show first.val ≤ keyed.val.length by omega, by simp, ?_⟩
      simp [alloc.vec.Vec.new])
  exact ⟨k1, gp, hres, hk1, hgp⟩

/-- The outer loop of `partition_by_position` collects the groups `grp` of the sorted keys. -/
theorem groups_loop_ok (goals : Slice MatchGoal) (keyed : alloc.vec.Vec (DataPosition × Std.Usize))
    (hk : ∀ x ∈ keyed.val, Bounded x.1 ∧ x.2.val < goals.val.length) :
    ∃ parts, merc_sabre.set_automaton.match_goal.partition_by_position_loop1 goals keyed
        (alloc.vec.Vec.new (alloc.vec.Vec MatchGoal)) 0#usize = ok parts ∧
      List.Forall₂ (fun (P : alloc.vec.Vec MatchGoal) G => List.Forall₂ (KeyClone goals.val) P.val G)
        parts.val (grp (keyed.val.map kf)) := by
  set KL := keyed.val.map kf with hKL
  have hKLlen : KL.length = keyed.val.length := by simp [hKL]
  apply exists_ok_of_spec
  unfold merc_sabre.set_automaton.match_goal.partition_by_position_loop1
  apply loop.spec_decr_nat
    (fun (p : alloc.vec.Vec (alloc.vec.Vec MatchGoal) × Std.Usize) => keyed.val.length - p.2.val)
    (fun p => p.2.val ≤ keyed.val.length ∧ ∃ dn, dn ++ grp (KL.drop p.2.val) = grp KL ∧
      List.Forall₂ (fun (P : alloc.vec.Vec MatchGoal) G => List.Forall₂ (KeyClone goals.val) P.val G)
        p.1.val dn)
  · rintro ⟨acc, k⟩ ⟨hkl, dn, hdn, hacc⟩
    dsimp only at hkl hdn hacc
    unfold merc_sabre.set_automaton.match_goal.partition_by_position_loop1.body
    have hmax := keyed.property
    by_cases h : k.val < keyed.val.length
    · obtain ⟨k1, gp, hgl, hk1, hgp⟩ := group_loop_ok goals keyed k h hk
      rw [← hKL] at hk1 hgp
      have hdrop : KL.drop k.val = kf keyed.val[k.val] :: KL.drop (k.val + 1) := by
        rw [List.drop_eq_getElem_cons (by rw [hKLlen]; exact h)]
        simp [hKL]
      set a := kf keyed.val[k.val]
      have hsplit := grp_cons a (KL.drop (k.val + 1))
      rw [← hdrop] at hsplit
      have hk1drop : KL.drop k1.val = (KL.drop k.val).dropWhile (cmpP a) := by
        rw [hk1, ← List.drop_drop]
        have e := (List.takeWhile_append_dropWhile (p := cmpP a) (l := KL.drop k.val))
        have e2 := List.drop_left (l₁ := (KL.drop k.val).takeWhile (cmpP a))
          (l₂ := (KL.drop k.val).dropWhile (cmpP a))
        rw [e] at e2
        exact e2
      have hlacc : acc.val.length < Std.Usize.max := by
        have h1 := congrArg List.length hdn
        rw [List.length_append, hsplit, List.length_cons] at h1
        have h2 := length_grp_le KL
        have h3 := hacc.length_eq
        omega
      obtain ⟨acc', hacc', haccv⟩ := push_ok acc gp hlacc
      simp only [(vec_len_lt _ _).2 h, ite_true, hgl, Std.bind_ok, uncurry_eq, hacc', WP.spec_ok]
      have hpos : 0 < ((KL.drop k.val).takeWhile (cmpP a)).length := by
        rw [hdrop, List.takeWhile_cons]
        simp [cmpP, Comparable]
      refine ⟨⟨by
          have := (List.takeWhile_append_dropWhile (p := cmpP a) (l := KL.drop k.val))
          have h4 := congrArg List.length this
          simp only [List.length_append, List.length_drop, hKLlen] at h4
          omega, dn ++ [(KL.drop k.val).takeWhile (cmpP a)], ?_, ?_⟩, by omega⟩
      · rw [hk1drop, List.append_assoc, List.singleton_append, ← hsplit, hdn]
      · rw [haccv]
        exact List.rel_append hacc (List.Forall₂.cons hgp List.Forall₂.nil)
    · have h' : ¬ k < alloc.vec.Vec.len keyed := fun h'' => h ((vec_len_lt _ _).1 h'')
      simp only [h', ite_false, WP.spec_ok]
      rw [List.drop_eq_nil_of_le (by rw [hKLlen]; omega), grp, List.append_nil] at hdn
      rw [← hdn]
      exact hacc
  · exact ⟨by simp, [], by simp, by simp [alloc.vec.Vec.new]⟩

/-- **`partition_by_position`** groups the goals by the groups `grp` of their keys
`(announcement position, index)` sorted by position. -/
theorem pbp_ok (goals : Slice MatchGoal) (hb : ∀ g ∈ goals.val, GoalBounded g) :
    ∃ parts KL, merc_sabre.set_automaton.match_goal.partition_by_position goals = ok parts ∧
      KL.Perm (annPos goals.val).zipIdx ∧ KSorted KL ∧
      List.Forall₂ (fun (P : alloc.vec.Vec MatchGoal) G => List.Forall₂ (KeyClone goals.val) P.val G)
        parts.val (grp KL) := by
  obtain ⟨keyed, hkeyed, hkv⟩ := keyed_loop_ok goals
  obtain ⟨s1, hs1, hperm, hsorted⟩ := core.slice.Slice.sort_unstable_spec _ pair_total pair_ltAgrees keyed.slice
  have hmem : ∀ x ∈ keyed.val, Bounded x.1 ∧ x.2.val < goals.val.length := by
    intro x hx
    have : kf x ∈ (annPos goals.val).zipIdx := hkv ▸ List.mem_map_of_mem hx
    rw [List.mem_zipIdx_iff_getElem?] at this
    simp only [kf, annPos, List.getElem?_map] at this
    obtain ⟨g, hg, hgx⟩ := Option.map_eq_some_iff.1 this
    have hlt : x.2.val < goals.val.length := (List.getElem?_eq_some_iff.1 hg).1
    refine ⟨(bounded_iff _).2 ?_, hlt⟩
    rw [← hgx]
    exact (bounded_iff _).1 (hb g (List.mem_of_getElem? hg)).1
  have hmem1 : ∀ x ∈ s1.val, Bounded x.1 ∧ x.2.val < goals.val.length :=
    fun x hx => hmem x (hperm.subset hx)
  obtain ⟨parts, hparts, hrel⟩ := groups_loop_ok goals ⟨s1⟩ hmem1
  refine ⟨parts, s1.val.map kf, ?_, ?_, ?_, hrel⟩
  · unfold merc_sabre.set_automaton.match_goal.partition_by_position
    simp only [hkeyed, Std.bind_ok, Std.uncurry_apply_pair, Std.lift, alloc.vec.Vec.deref_mut, hs1]
    exact hparts
  · rw [← hkv]; exact hperm.map _
  · unfold KSorted
    rw [List.pairwise_map]
    refine hsorted.imp fun {a b} hab => ?_
    rw [pair_cmp_ok] at hab
    intro e
    apply hab
    simp only [keyCmp, kf] at e ⊢
    rw [e]
    rfl

/-! ### `partition` -/

theorem is_empty_ok (p : DataPosition) (hb : Bounded p) :
    merc_sabre.utilities.data_position.DataPosition.is_empty p = ok (decide (toPos p = [])) := by
  obtain ⟨l, hl, hlv⟩ := len_ok p hb
  have hl' : smallvec.SmallVec.len (ArrayT4.Insts.SmallvecArray Std.Usize)
      (merc_sabre.utilities.position.ExplicitPosition.indices p) = ok l := by
    simpa [merc_sabre.utilities.data_position.DataPosition.len,
      merc_sabre.utilities.position.ExplicitPosition.len] using hl
  simp only [merc_sabre.utilities.data_position.DataPosition.is_empty,
    merc_sabre.utilities.position.ExplicitPosition.is_empty]
  simp only [hl', Std.bind_ok, ok.injEq, decide_eq_decide]
  rw [toPos_eq, List.map_eq_nil_iff, ← List.length_eq_zero_iff, ← hlv]
  constructor
  · intro h; rw [h]; rfl
  · intro h; exact UScalar.eq_of_val_eq (by simpa using h)

/-- The first loop of `partition` decides whether a goal is announced at the root. -/
theorem has_root_ok (goals : alloc.vec.Vec MatchGoal) (hb : ∀ g ∈ goals.val, GoalBounded g) :
    ∃ r, merc_sabre.set_automaton.match_goal.MatchGoal.partition_loop goals false 0#usize = ok r ∧
      (r = true ↔ ∃ g ∈ goals.val, toPos g.announcement.position = []) := by
  apply exists_ok_of_spec
  unfold merc_sabre.set_automaton.match_goal.MatchGoal.partition_loop
  apply loop.spec_decr_nat
    (fun (p : Bool × Std.Usize) => goals.val.length - p.2.val)
    (fun p => p.2.val ≤ goals.val.length ∧
      (p.1 = true ↔ ∃ g ∈ goals.val.take p.2.val, toPos g.announcement.position = []))
  · rintro ⟨r, i⟩ ⟨hle, hr⟩
    dsimp only at hle hr
    unfold merc_sabre.set_automaton.match_goal.MatchGoal.partition_loop.body
    have hmax := goals.property
    by_cases h : i.val < goals.val.length
    · obtain ⟨j, hj, hjv⟩ := usize_succ_ok i (by scalar_tac)
      have hgb := (hb _ (List.getElem_mem h)).1
      simp only [(vec_len_lt _ _).2 h, ite_true, vec_index_ok _ _ h, Std.bind_ok,
        is_empty_ok _ hgb]
      by_cases he : toPos (goals.val[i.val]).announcement.position = []
      · simp only [he, decide_true, ite_true, Std.bind_ok, hj, WP.spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        simp only [true_iff, hjv]
        exact (exists_take_succ _ _ h _).2 (Or.inr he)
      · simp only [he, decide_false, Bool.false_eq_true, ite_false, Std.bind_ok, hj, WP.spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        rw [hjv, exists_take_succ _ _ h, hr]
        simp [he]
    · have h' : ¬ i < alloc.vec.Vec.len goals := fun h'' => h ((vec_len_lt _ _).1 h'')
      simp only [h', ite_false, WP.spec_ok]
      rw [show i.val = goals.val.length by omega, List.take_length] at hr
      exact hr
  · exact ⟨by simp, by simp⟩

/-- What `partition` guarantees about its parts: they are non-empty, they are copies of the
goals, and read on the theory they are the classes of `AnnCmp`, each once. -/
structure PartsOK (goals : List MatchGoal) (parts : List (alloc.vec.Vec MatchGoal)) : Prop where
  ne : ∀ P ∈ parts, P.val ≠ []
  clone : ∃ L, L.Perm goals ∧ List.Forall₂ (GoalClone) L (parts.flatMap (·.val))
  nodup : (parts.map fun P => absGoals P.val).Nodup
  classes : (parts.map fun P => absGoals P.val).toFinset = classesBy AnnCmp (absGoals goals)

theorem forall₂_left {α β : Type} {R : α → β → Prop} {l1 : List α} {l2 : List β}
    (h : List.Forall₂ R l1 l2) {x : α} (hx : x ∈ l1) : ∃ y ∈ l2, R x y := by
  induction h with
  | nil => simp at hx
  | cons hr _ ih =>
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨y, hy, hxy⟩ := ih hx
      exact ⟨y, List.mem_cons_of_mem _ hy, hxy⟩

theorem forall₂_right {α β : Type} {R : α → β → Prop} {l1 : List α} {l2 : List β}
    (h : List.Forall₂ R l1 l2) {y : β} (hy : y ∈ l2) : ∃ x ∈ l1, R x y := by
  induction h with
  | nil => simp at hy
  | cons hr _ ih =>
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨x, hx, hxy⟩ := ih hy
      exact ⟨x, List.mem_cons_of_mem _ hx, hxy⟩

theorem forall₂_flatten {α β : Type} {R : α → β → Prop} {ps : List (alloc.vec.Vec β)}
    {gs : List (List α)} (h : List.Forall₂ (fun (P : alloc.vec.Vec β) G =>
      List.Forall₂ (fun g b => R b g) P.val G) ps gs) :
    List.Forall₂ R gs.flatten (ps.flatMap (·.val)) := by
  induction h with
  | nil => simp
  | cons hr _ ih =>
    rw [List.flatten_cons, List.flatMap_cons]
    exact List.rel_append (List.Forall₂.flip hr) ih

theorem zipIdx_map_getD (goals : List MatchGoal) (g0 : MatchGoal) :
    ((annPos goals).zipIdx).map (fun b => goals.getD b.2 g0) = goals := by
  apply List.ext_getElem
  · simp [annPos]
  · intro i h1 h2
    simp [List.getElem_zipIdx, List.getElem?_eq_getElem h2]

/-- Read on the theory, the groups `grp` of the sorted keys are the classes of `AnnCmp`. -/
theorem parts_abs (goals : List MatchGoal) (parts : List (alloc.vec.Vec MatchGoal))
    (KL : List (Position × ℕ)) (hperm : KL.Perm (annPos goals).zipIdx) (hs : KSorted KL)
    (hrel : List.Forall₂ (fun (P : alloc.vec.Vec MatchGoal) G =>
      List.Forall₂ (KeyClone goals) P.val G) parts (grp KL)) :
    PartsOK goals parts := by
  -- the keys
  have hK1 : ∀ b ∈ KL, ∃ h : b.2 < goals.length,
      b.1 = toPos goals[b.2].announcement.position := by
    intro b hb
    have hz := hperm.subset hb
    rw [List.mem_zipIdx_iff_getElem?] at hz
    simp only [annPos, List.getElem?_map] at hz
    obtain ⟨g, hg, hgb⟩ := Option.map_eq_some_iff.1 hz
    obtain ⟨hlt, hgl⟩ := List.getElem?_eq_some_iff.1 hg
    exact ⟨hlt, by rw [← hgb, hgl]⟩
  have hK2 : ∀ j (h : j < goals.length), (toPos goals[j].announcement.position, j) ∈ KL := by
    intro j h
    apply hperm.symm.subset
    rw [List.mem_zipIdx_iff_getElem?]
    simp [annPos, h]
  have hlen := hrel.length_eq
  -- the parts read on the theory
  have hmemP : ∀ m (hm : m < parts.length) u,
      u ∈ absGoals parts[m].val ↔ ∃ b ∈ (grp KL)[m]'(hlen ▸ hm),
        ∃ h : b.2 < goals.length, u = absGoal goals[b.2] := by
    intro m hm u
    have hr := List.forall₂_iff_get.1 hrel |>.2 m hm (hlen ▸ hm)
    simp only [List.get_eq_getElem] at hr
    simp only [absGoals, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨g, hg, rfl⟩
      obtain ⟨b, hb, h, hc⟩ := forall₂_left hr hg
      exact ⟨b, hb, h, absGoal_of_goalClone hc⟩
    · rintro ⟨b, hb, h, rfl⟩
      obtain ⟨g, hg, h', hc⟩ := forall₂_right hr hb
      exact ⟨g, hg, absGoal_of_goalClone hc⟩
  have hGKL : ∀ m (hm : m < (grp KL).length), ∀ b ∈ (grp KL)[m], b ∈ KL := by
    intro m hm b hb
    rw [← grp_flatten KL]
    exact List.mem_flatten.2 ⟨_, List.getElem_mem hm, hb⟩
  have hpos : ∀ m (hm : m < (grp KL).length), ∀ b ∈ (grp KL)[m], ∀ h : b.2 < goals.length,
      (absGoal goals[b.2]).announcement.pos = b.1 := by
    intro m hm b hb h
    obtain ⟨h', e⟩ := hK1 b (hGKL m hm b hb)
    simp [absGoal, absAnn, e]
  have hsep := List.pairwise_iff_getElem.1 (grp_sep KL hs)
  -- keys of different groups are incomparable
  have hdiff : ∀ m m' (hm : m < (grp KL).length) (hm' : m' < (grp KL).length), m ≠ m' →
      ∀ b ∈ (grp KL)[m], ∀ c ∈ (grp KL)[m'], ¬ Comparable b.1 c.1 := by
    intro m m' hm hm' hne b hb c hc hbc
    rcases lt_or_gt_of_ne hne with h | h
    · exact hsep m m' hm hm' h b hb c hc hbc
    · exact hsep m' m hm' hm h c hc b hb (Or.symm hbc)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- non-empty
    intro P hP
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hP
    have hr := List.forall₂_iff_get.1 hrel |>.2 m hm (hlen ▸ hm)
    simp only [List.get_eq_getElem] at hr
    obtain ⟨a, r, hG, -⟩ := grp_head KL _ (List.getElem_mem (hlen ▸ hm))
    rw [hG] at hr
    intro e
    rw [e] at hr
    cases hr
  · -- copies
    rcases goals with _ | ⟨g0, gs⟩
    · have hKL : KL = [] := by simpa [annPos] using hperm
      subst hKL
      have : parts = [] := by simpa [grp] using hrel
      subst this
      exact ⟨[], by simp, by simp⟩
    · refine ⟨KL.map fun b => (g0 :: gs).getD b.2 g0, ?_, ?_⟩
      · have := hperm.map (fun b => (g0 :: gs).getD b.2 g0)
        rwa [zipIdx_map_getD] at this
      · have h1 : List.Forall₂ (fun b g => GoalClone ((g0 :: gs).getD b.2 g0) g)
            (grp KL).flatten (parts.flatMap (·.val)) := by
          apply forall₂_flatten
          refine hrel.imp fun {P G} h => h.imp fun {g b} hgb => ?_
          obtain ⟨hlt, hc⟩ := hgb
          rwa [List.getD_eq_getElem _ _ hlt]
        rw [grp_flatten] at h1
        exact List.forall₂_map_left_iff.2 h1
  · -- each class once
    rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
    intro i j hi hj hij e
    simp only [List.length_map] at hi hj
    simp only [List.getElem_map] at e
    have hi' : i < (grp KL).length := hlen ▸ hi
    have hj' : j < (grp KL).length := hlen ▸ hj
    obtain ⟨a, r, hG, -⟩ := grp_head KL _ (List.getElem_mem hi')
    have ha : a ∈ (grp KL)[i] := by rw [hG]; exact List.mem_cons_self
    obtain ⟨h, -⟩ := hK1 a (hGKL i hi' a ha)
    have hu : absGoal goals[a.2] ∈ absGoals parts[j].val := by
      rw [← e]; exact (hmemP i hi _).2 ⟨a, ha, h, rfl⟩
    obtain ⟨c, hc, h', e'⟩ := (hmemP j hj _).1 hu
    have this : (absGoal goals[a.2]).announcement.pos = (absGoal goals[c.2]).announcement.pos := by rw [e']
    rw [hpos i hi' a ha h, hpos j hj' c hc h'] at this
    exact hdiff i j hi' hj' (Nat.ne_of_lt hij) a ha c hc (this ▸ Or.inl (List.prefix_refl _))
  · -- the classes
    symm
    apply classesBy_eq (fun g h d => Or.symm d)
    · intro g hg
      simp only [absGoals, List.mem_toFinset, List.mem_map] at hg
      obtain ⟨g', hg', rfl⟩ := hg
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg'
      have hk := hK2 j hj
      rw [← grp_flatten KL, List.mem_flatten] at hk
      obtain ⟨G, hG, hkG⟩ := hk
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hG
      refine ⟨absGoals parts[m].val, ?_, ?_⟩
      · simp only [List.mem_toFinset, List.mem_map]
        exact ⟨parts[m], List.getElem_mem _, rfl⟩
      · exact (hmemP m (hlen ▸ hm) _).2 ⟨_, hkG, hj, rfl⟩
    · intro K hK u hu
      simp only [List.mem_toFinset, List.mem_map] at hK
      obtain ⟨P, hP, rfl⟩ := hK
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hP
      obtain ⟨b, -, h, rfl⟩ := (hmemP m hm _).1 hu
      simp only [absGoals, List.mem_toFinset, List.mem_map]
      exact ⟨_, List.getElem_mem h, rfl⟩
    · intro K hK
      simp only [List.mem_toFinset, List.mem_map] at hK
      obtain ⟨P, hP, rfl⟩ := hK
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hP
      have hm' : m < (grp KL).length := hlen ▸ hm
      obtain ⟨a, r, hG, hr⟩ := grp_head KL _ (List.getElem_mem hm')
      have ha : a ∈ (grp KL)[m] := by rw [hG]; exact List.mem_cons_self
      obtain ⟨h, -⟩ := hK1 a (hGKL m hm' a ha)
      refine ⟨absGoal goals[a.2], (hmemP m hm _).2 ⟨a, ha, h, rfl⟩, fun u hu => ?_⟩
      obtain ⟨b, hb, hb', rfl⟩ := (hmemP m hm _).1 hu
      have hbr : b = a ∨ b ∈ r := by rw [hG] at hb; exact List.mem_cons.1 hb
      rcases hbr with rfl | hbr
      · exact Relation.ReflTransGen.refl
      · apply Relation.ReflTransGen.single
        refine ⟨?_, ?_⟩
        · show Comparable _ _
          rw [hpos m hm' a ha h, hpos m hm' b hb hb']
          exact hr b hbr
        · simp only [absGoals, List.mem_toFinset, List.mem_map]
          exact ⟨_, List.getElem_mem hb', rfl⟩
    · intro K hK u hu v hv huv
      simp only [List.mem_toFinset, List.mem_map] at hK
      obtain ⟨P, hP, rfl⟩ := hK
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hP
      have hm' : m < (grp KL).length := hlen ▸ hm
      obtain ⟨b, hb, h, rfl⟩ := (hmemP m hm _).1 hu
      simp only [absGoals, List.mem_toFinset, List.mem_map] at hv
      obtain ⟨g', hg', rfl⟩ := hv
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg'
      have hk := hK2 j hj
      rw [← grp_flatten KL, List.mem_flatten] at hk
      obtain ⟨G, hG, hkG⟩ := hk
      obtain ⟨m', hm'', rfl⟩ := List.getElem_of_mem hG
      by_cases e : m = m'
      · subst e
        exact (hmemP m hm _).2 ⟨_, hkG, hj, rfl⟩
      · exfalso
        have hc : Comparable b.1 (toPos goals[j].announcement.position) := by
          have := huv
          rwa [hpos m hm' b hb h, hpos m' hm'' _ hkG hj] at this
        exact hdiff m m' hm' hm'' e b hb _ hkG hc

/-- **`partition`** splits the goals into the classes of `AnnCmp`. -/
theorem partition_ok (nmg : alloc.vec.Vec MatchGoal) (hb : ∀ g ∈ nmg.val, GoalBounded g) :
    ∃ parts, merc_sabre.set_automaton.match_goal.MatchGoal.partition nmg = ok parts ∧
      PartsOK nmg.val parts.val := by
  obtain ⟨r, hr, hrv⟩ := has_root_ok nmg hb
  by_cases hroot : r = true
  · obtain ⟨g0, hg0, hg0r⟩ := hrv.1 hroot
    obtain ⟨v, hv, hvv⟩ := push_ok (alloc.vec.Vec.new (alloc.vec.Vec MatchGoal)) nmg
      (by simp [alloc.vec.Vec.new]; scalar_tac)
    refine ⟨v, ?_, ?_⟩
    · unfold merc_sabre.set_automaton.match_goal.MatchGoal.partition
      simp only [hr, hroot, ite_true, hv, Std.bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true,
        ite_false]
    · have hv1 : v.val = [nmg] := by simpa [alloc.vec.Vec.new] using hvv
      rw [hv1]
      refine ⟨?_, ⟨nmg.val, List.Perm.refl _, ?_⟩, by simp, ?_⟩
      · intro P hP
        rw [List.mem_singleton.1 hP]
        exact List.ne_nil_of_mem hg0
      · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        exact List.forall₂_same.2 fun g _ =>
          (⟨List.forall₂_same.2 fun mo _ => ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩ : GoalClone g g)
      · simp only [List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
          insert_empty_eq]
        symm
        apply classesBy_eq (fun g h d => Or.symm d)
        · intro g hg; exact ⟨_, Finset.mem_singleton_self _, hg⟩
        · intro K hK; rw [Finset.mem_singleton.1 hK]
        · intro K hK
          rw [Finset.mem_singleton.1 hK]
          have hX : absGoal g0 ∈ absGoals nmg.val := by
            simp only [absGoals, List.mem_toFinset, List.mem_map]; exact ⟨g0, hg0, rfl⟩
          refine ⟨absGoal g0, hX, fun u hu => Relation.ReflTransGen.single ⟨?_, hu⟩⟩
          left
          show (absGoal g0).announcement.pos <+: _
          simp only [absGoal, absAnn, hg0r]
          exact List.nil_prefix
        · intro K hK u _ v hv _; rw [Finset.mem_singleton.1 hK]; exact hv
  · have hrf : r = false := by simpa using hroot
    have hd : (alloc.vec.Vec.deref nmg).val = nmg.val := by simp [alloc.vec.Vec.deref]
    obtain ⟨parts, KL, hp, hperm, hs, hrel⟩ := pbp_ok (alloc.vec.Vec.deref nmg)
      (by rw [hd]; exact hb)
    rw [hd] at hperm hrel
    refine ⟨parts, ?_, parts_abs nmg.val parts.val KL hperm hs hrel⟩
    unfold merc_sabre.set_automaton.match_goal.MatchGoal.partition
    simp only [hr, hrf, Bool.false_eq_true, ite_false, hp, Std.bind_ok, Std.uncurry_apply_pair,
      ite_true]

end MercVerified.Sabre.Proofs
