module

public import MercVerified.Sabre.Proofs.Destinations_Proofs
import all MercVerified.Sabre.Proofs.Basic_Proofs
import all Aeneas.Std.Alloc.Vec
import all Aeneas.Std.Slice
import all MercVerified.Code.Funs

@[expose] public section

noncomputable section

/-!
# One transition: `derive_transition`

Towards `DeriveTransitionSpec` of `MercVerified.Sabre.SetAutomatonStep`.

* `mercDests`: the destinations merc computes, read on the theory: one destination per class of
  goals announced at comparable positions (merc's `partition`), with the fresh goals at the
  argument positions `l.i` that the class has an obligation at, and the initial state at the
  other argument positions.
* `deltaBy_eq_mercDests`: these are the destinations `deltaBy (MercDepends ar Ls)` of the theory,
  when the goals of the derivative have their obligations below their announcements and none of
  them is fresh, and there is at least one pattern.

Machine-generated; may be freely edited or regenerated (see AGENTS.md).
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open MercLib.SetAutomaton
open verified
open MercVerified.Sabre

namespace MercVerified.Sabre.Proofs

section Generic

variable {F : Type} [DecidableEq F]

/-! ### merc's destinations read on the theory -/

/-- The argument numbers `1, …, ar f`. -/
def argPos (ar : F → ℕ) (f : F) : Finset ℕ := (Finset.range (ar f)).image (· + 1)

/-- The fresh goals at the argument positions where the goals `K` have an obligation. -/
def freshAt (ar : F → ℕ) (Ls : Finset (Pat F)) (l : Position) (f : F) (K : State F) :
    State F :=
  (freshGoals ar Ls l f).filter fun h => ∃ g ∈ K, h.announcement.pos ∈ pos g.obligations

/-- **merc's destinations**, for the goals `X` of the derivative without the fresh goals: per
class of `AnnCmp`, the class with the fresh goals at its obligation positions, shortened by the
`gcp` of the class; and the initial state at the argument positions where no goal has an
obligation. -/
def mercDests (ar : F → ℕ) (Ls : Finset (Pat F)) (l : Position) (f : F) (X : State F) :
    Finset (Config F) :=
  (classesBy AnnCmp X).image
      (fun K => ⟨shortenState (gcpOf K) (K ∪ freshAt ar Ls l f K), gcpOf K⟩) ∪
    ((argPos ar f).filter fun i => ∀ g ∈ X, l ++ [i] ∉ pos g.obligations).image
      fun i => ⟨initial Ls, l ++ [i]⟩

/-- What the goals `X` of the derivative must satisfy for merc's destinations to be the
theory's: obligations below announcements, and no goal is a fresh goal. -/
structure XHyp (ar : F → ℕ) (Ls : Finset (Pat F)) (l : Position) (f : F) (X : State F) :
    Prop where
  below : ∀ g ∈ X, ∀ a ∈ g.obligations, g.announcement.pos <+: a.pos
  nonfresh : ∀ g ∈ X, g ∉ freshGoals ar Ls l f

theorem deriv_split (ar : F → ℕ) (Ls : Finset (Pat F)) (s : State F) (l : Position) (f : F) :
    deriv ar Ls s l f = deriv ar ∅ s l f ∪ freshGoals ar Ls l f := by
  simp only [deriv, freshGoals, Finset.biUnion_empty, Finset.union_empty]

theorem mem_freshGoals (ar : F → ℕ) (Ls : Finset (Pat F)) (l : Position) (f : F)
    (h : Goal F) : h ∈ freshGoals ar Ls l f ↔
      ∃ p ∈ Ls, ∃ i ∈ argPos ar f, ⟨{⟨p, l ++ [i]⟩}, ⟨p, l ++ [i]⟩⟩ = h := by
  simp only [freshGoals, argPos, Finset.mem_biUnion, Finset.mem_image]

omit [DecidableEq F] in
theorem mem_pos (G : Finset (At F)) (q : Position) : q ∈ pos G ↔ ∃ a ∈ G, a.pos = q := by
  simp only [pos, Finset.mem_image]

theorem pos_fresh {ar : F → ℕ} {Ls : Finset (Pat F)} {l : Position} {f : F} {h : Goal F}
    (hh : h ∈ freshGoals ar Ls l f) : pos h.obligations = {h.announcement.pos} := by
  obtain ⟨p, -, i, -, rfl⟩ := (mem_freshGoals ar Ls l f h).1 hh
  simp [pos]

omit [DecidableEq F] in
theorem depends_iff (g h : Goal F) : Depends g h ↔ ∃ q, q ∈ pos g.obligations ∧ q ∈ pos h.obligations := by
  simp only [Depends, Finset.Nonempty, Finset.mem_inter]

omit [DecidableEq F] in
theorem annCmp_symm (g h : Goal F) (d : AnnCmp g h) : AnnCmp h g := Or.symm d

theorem mercDepends_symm (ar : F → ℕ) (Ls : Finset (Pat F)) (l : Position) (f : F)
    (g h : Goal F) (d : MercDepends ar Ls l f g h) : MercDepends ar Ls l f h g := by
  rcases d with d | ⟨h1, h2, h3⟩
  · left
    rw [depends_iff] at d ⊢
    obtain ⟨q, h1, h2⟩ := d
    exact ⟨q, h2, h1⟩
  · exact Or.inr ⟨h2, h1, Or.symm h3⟩

/-- Goals of `X` that share an obligation position announce at comparable positions. -/
theorem annCmp_of_shared {ar : F → ℕ} {Ls : Finset (Pat F)} {l : Position} {f : F}
    {X : State F} (hX : XHyp ar Ls l f X) {g h : Goal F} (hg : g ∈ X) (hh : h ∈ X) {q : Position}
    (hqg : q ∈ pos g.obligations) (hqh : q ∈ pos h.obligations) : AnnCmp g h := by
  obtain ⟨a, ha, rfl⟩ := (mem_pos _ _).1 hqg
  obtain ⟨b, hb, e⟩ := (mem_pos _ _).1 hqh
  exact cmp_of_prefix (hX.below g hg a ha) (e ▸ hX.below h hh b hb)

/-- Adding goals announced below the `gcp` of a class does not change it. -/
theorem gcpOf_union_of_below {C D : State F} {g0 : Goal F} (hg0 : g0 ∈ C)
    (hD : ∀ h ∈ D, gcpOf C <+: h.announcement.pos) : gcpOf (C ∪ D) = gcpOf C := by
  have hm : g0.announcement.pos ∈ posMA C := Finset.mem_image_of_mem _ hg0
  unfold gcpOf posMA
  rw [Finset.image_union]
  apply gcp_eq_of (p0 := g0.announcement.pos) (Finset.mem_union_left _ hm)
  · intro q hq
    rcases Finset.mem_union.1 hq with hq | hq
    · exact (gcp_spec hm).1 q hq
    · obtain ⟨h, hh, rfl⟩ := Finset.mem_image.1 hq
      exact hD h hh
  · intro d hd
    exact (gcp_spec hm).2 d fun q hq => hd q (Finset.mem_union_left _ hq)

theorem gcpOf_freshI {Ls : Finset (Pat F)} (hLs : Ls.Nonempty) (q : Position) :
    gcpOf (freshI Ls q) = q := by
  obtain ⟨p0, hp0⟩ := hLs
  have hq : q ∈ posMA (freshI Ls q) := by
    simp only [posMA, freshI, Finset.mem_image]
    exact ⟨_, ⟨p0, hp0, rfl⟩, rfl⟩
  unfold gcpOf
  apply gcp_eq_of hq
  · intro q' hq'
    simp only [posMA, freshI, Finset.mem_image] at hq'
    obtain ⟨_, ⟨p, -, rfl⟩, rfl⟩ := hq'
    exact List.prefix_refl _
  · intro d hd
    exact hd q hq

theorem lift_freshI {Ls : Finset (Pat F)} (hLs : Ls.Nonempty) (q : Position) :
    MercLib.SetAutomaton.lift (freshI Ls q) = initial Ls := by
  unfold MercLib.SetAutomaton.lift
  rw [gcpOf_freshI hLs]
  unfold freshI initial
  rw [Finset.image_image]
  apply Finset.image_congr
  intro p _
  simp [shorten]

/-- **merc's destinations are the theory's.** -/
theorem deltaBy_eq_mercDests (ar : F → ℕ) (Ls : Finset (Pat F)) (s : State F) (l : Position)
    (f : F) (hX : XHyp ar Ls l f (deriv ar ∅ s l f)) (hLs : Ls.Nonempty) :
    deltaBy (MercDepends ar Ls) ar Ls s l f = mercDests ar Ls l f (deriv ar ∅ s l f) := by
  rw [deltaBy, deriv_split]
  generalize deriv ar ∅ s l f = X at hX ⊢
  -- The blocks: the classes of `AnnCmp` with their fresh goals, and the lone fresh positions.
  let B : Finset (State F) :=
    (classesBy AnnCmp X).image (fun C => C ∪ freshAt ar Ls l f C) ∪
      ((argPos ar f).filter fun i => ∀ g ∈ X, l ++ [i] ∉ pos g.obligations).image
        fun i => freshI Ls (l ++ [i])
  have hfrY : ∀ h ∈ freshGoals ar Ls l f, h ∈ X ∪ freshGoals ar Ls l f :=
    fun h hh => Finset.mem_union_right _ hh
  have hdep_fresh : ∀ u v, MercDepends ar Ls l f u v →
      (u ∈ freshGoals ar Ls l f ∨ v ∈ freshGoals ar Ls l f) → Depends u v := by
    rintro u v (d | ⟨h1, h2, -⟩) hf
    · exact d
    · rcases hf with hf | hf
      · exact absurd hf h1
      · exact absurd hf h2
  have hB : classesBy (MercDepends ar Ls l f) (X ∪ freshGoals ar Ls l f) = B := by
    apply classesBy_eq (mercDepends_symm ar Ls l f) B
    · -- cover
      intro g hg
      rcases Finset.mem_union.1 hg with hg | hg
      · refine ⟨classOfBy AnnCmp X g ∪ freshAt ar Ls l f (classOfBy AnnCmp X g), ?_,
          Finset.mem_union_left _ (self_mem_classOf X g)⟩
        exact Finset.mem_union_left _ (Finset.mem_image.2
          ⟨_, Finset.mem_image.2 ⟨g, hg, rfl⟩, rfl⟩)
      · obtain ⟨p, hp, i, hi, rfl⟩ := (mem_freshGoals ar Ls l f g).1 hg
        by_cases hx : ∃ x ∈ X, l ++ [i] ∈ pos x.obligations
        · obtain ⟨x, hx, hxp⟩ := hx
          refine ⟨classOfBy AnnCmp X x ∪ freshAt ar Ls l f (classOfBy AnnCmp X x), ?_, ?_⟩
          · exact Finset.mem_union_left _ (Finset.mem_image.2
              ⟨_, Finset.mem_image.2 ⟨x, hx, rfl⟩, rfl⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.2
              ⟨hg, x, self_mem_classOf X x, hxp⟩)
        · push Not at hx
          refine ⟨freshI Ls (l ++ [i]), Finset.mem_union_right _ (Finset.mem_image.2
            ⟨i, Finset.mem_filter.2 ⟨hi, hx⟩, rfl⟩), ?_⟩
          exact Finset.mem_image.2 ⟨p, hp, rfl⟩
    · -- subsets
      intro K hK
      rcases Finset.mem_union.1 hK with hK | hK
      · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.1 hK
        obtain ⟨g0, hg0, rfl⟩ := Finset.mem_image.1 hC
        apply Finset.union_subset
        · exact (classOf_subset hg0).trans Finset.subset_union_left
        · exact (Finset.filter_subset _ _).trans Finset.subset_union_right
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hK
        intro h hh
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hh
        exact hfrY _ ((mem_freshGoals ar Ls l f _).2 ⟨p, hp, i, (Finset.mem_filter.1 hi).1, rfl⟩)
    · -- generators
      intro K hK
      rcases Finset.mem_union.1 hK with hK | hK
      · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.1 hK
        obtain ⟨g0, hg0, rfl⟩ := Finset.mem_image.1 hC
        have hrch : ∀ h ∈ classOfBy AnnCmp X g0,
            Rch (MercDepends ar Ls l f) (X ∪ freshGoals ar Ls l f) g0 h := fun h hh =>
          (rch_mono hg0 Finset.subset_union_left
            (fun u hu v hv d => Or.inr ⟨hX.nonfresh u hu, hX.nonfresh v hv, d⟩)
            (rch_of_mem hh)).1
        refine ⟨g0, Finset.mem_union_left _ (self_mem_classOf X g0), fun h hh => ?_⟩
        rcases Finset.mem_union.1 hh with hh | hh
        · exact hrch h hh
        · obtain ⟨hfr, w, hw, hwp⟩ := Finset.mem_filter.1 hh
          refine (hrch w hw).tail ⟨Or.inl ((depends_iff _ _).2 ⟨h.announcement.pos, hwp, ?_⟩), hfrY h hfr⟩
          rw [pos_fresh hfr]; exact Finset.mem_singleton_self _
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hK
        obtain ⟨p0, hp0⟩ := hLs
        have hfr : ∀ p ∈ Ls, (⟨{⟨p, l ++ [i]⟩}, ⟨p, l ++ [i]⟩⟩ : Goal F) ∈
            freshGoals ar Ls l f := fun p hp =>
          (mem_freshGoals ar Ls l f _).2 ⟨p, hp, i, (Finset.mem_filter.1 hi).1, rfl⟩
        refine ⟨⟨{⟨p0, l ++ [i]⟩}, ⟨p0, l ++ [i]⟩⟩, Finset.mem_image.2 ⟨p0, hp0, rfl⟩,
          fun h hh => ?_⟩
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hh
        refine Relation.ReflTransGen.single ⟨Or.inl ((depends_iff _ _).2 ⟨l ++ [i], ?_, ?_⟩),
          hfrY _ (hfr p hp)⟩ <;> simp [pos]
    · -- separation
      intro K hK u hu v hv d
      rcases Finset.mem_union.1 hK with hK | hK
      · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.1 hK
        obtain ⟨g0, hg0, rfl⟩ := Finset.mem_image.1 hC
        rcases Finset.mem_union.1 hu with hu | hu
        · have huX := classOf_subset hg0 hu
          rcases Finset.mem_union.1 hv with hv | hv
          · refine Finset.mem_union_left _ (classOf_closed hg0 hu hv ?_)
            rcases d with d | ⟨-, -, d⟩
            · obtain ⟨q, h1, h2⟩ := (depends_iff _ _).1 d
              exact annCmp_of_shared hX huX hv h1 h2
            · exact d
          · obtain ⟨q, h1, h2⟩ := (depends_iff _ _).1 (hdep_fresh u v d (Or.inr hv))
            rw [pos_fresh hv, Finset.mem_singleton] at h2
            subst h2
            exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hv, u, hu, h1⟩)
        · obtain ⟨hufr, w, hw, hwp⟩ := Finset.mem_filter.1 hu
          obtain ⟨q, h1, h2⟩ := (depends_iff _ _).1 (hdep_fresh u v d (Or.inl hufr))
          rw [pos_fresh hufr, Finset.mem_singleton] at h1
          subst h1
          rcases Finset.mem_union.1 hv with hv | hv
          · exact Finset.mem_union_left _ (classOf_closed hg0 hw hv
              (annCmp_of_shared hX (classOf_subset hg0 hw) hv hwp h2))
          · rw [pos_fresh hv, Finset.mem_singleton] at h2
            exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hv, w, hw, h2 ▸ hwp⟩)
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hK
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hu
        have hufr : (⟨{⟨p, l ++ [i]⟩}, ⟨p, l ++ [i]⟩⟩ : Goal F) ∈ freshGoals ar Ls l f :=
          (mem_freshGoals ar Ls l f _).2 ⟨p, hp, i, (Finset.mem_filter.1 hi).1, rfl⟩
        obtain ⟨q, h1, h2⟩ := (depends_iff _ _).1 (hdep_fresh _ v d (Or.inl hufr))
        rw [pos_fresh hufr, Finset.mem_singleton] at h1
        subst h1
        rcases Finset.mem_union.1 hv with hv | hv
        · exact absurd h2 ((Finset.mem_filter.1 hi).2 v hv)
        · obtain ⟨p', hp', j, -, rfl⟩ := (mem_freshGoals ar Ls l f v).1 hv
          simp only [pos, Finset.image_singleton, Finset.mem_singleton, List.append_cancel_left_eq,
            List.cons.injEq, and_true] at h2
          subst h2
          exact Finset.mem_image.2 ⟨p', hp', rfl⟩
  rw [hB]
  unfold mercDests
  rw [Finset.image_union, Finset.image_image, Finset.image_image]
  congr 1
  · apply Finset.image_congr
    intro C hC
    obtain ⟨g0, hg0, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hC)
    have e : gcpOf (classOfBy AnnCmp X g0 ∪ freshAt ar Ls l f (classOfBy AnnCmp X g0)) =
        gcpOf (classOfBy AnnCmp X g0) := by
      apply gcpOf_union_of_below (self_mem_classOf X g0)
      intro h hh
      obtain ⟨-, w, hw, hwp⟩ := Finset.mem_filter.1 hh
      obtain ⟨a, ha, e⟩ := (mem_pos _ _).1 hwp
      have hw1 : gcpOf (classOfBy AnnCmp X g0) <+: w.announcement.pos := by
        have hm : w.announcement.pos ∈ posMA (classOfBy AnnCmp X g0) := Finset.mem_image_of_mem _ hw
        exact (gcp_spec hm).1 _ hm
      exact hw1.trans (e ▸ hX.below w (classOf_subset hg0 hw) a ha)
    simp only [Function.comp, MercLib.SetAutomaton.lift, e]
    rfl
  · apply Finset.image_congr
    intro i _
    simp only [Function.comp, lift_freshI hLs, gcpOf_freshI hLs]

/-! ### The goals of the derivative satisfy the hypotheses -/

/-- `StepInv`'s conditions 1 and 5, read on the theory. -/
structure SHyp (l : Position) (S : State F) : Prop where
  below : ∀ G ∈ S, ∀ a ∈ G.obligations, G.announcement.pos <+: a.pos
  cmp : ∀ G ∈ S, ∀ a ∈ G.obligations, Comparable a.pos l → a.pos = l

/-- An obligation comparable to an argument position `l.i` is at `l.i` (merc's test for the fresh
goals agrees with the theory's). -/
def CmpHyp (l : Position) (X : State F) : Prop :=
  ∀ g ∈ X, ∀ a ∈ g.obligations, ∀ i, Comparable a.pos (l ++ [i]) → a.pos = l ++ [i]

theorem mem_reduce {ar : F → ℕ} {A : Finset (At F)} {f : F} {l : Position} {x : At F}
    (hx : x ∈ reduce ar A f l) :
    (x ∈ A ∧ x.pos ≠ l) ∨ ((∃ a ∈ A, a.pos = l) ∧ ∃ i, x.pos = l ++ [i]) := by
  unfold reduce at hx
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion] at hx
  rcases hx with h | ⟨a, ⟨ha, hal⟩, i, -, hx⟩
  · exact Or.inl h
  · right
    refine ⟨⟨a, ha, hal⟩, i, ?_⟩
    split at hx
    · split_ifs at hx
      · simp at hx
      · rw [Finset.mem_singleton] at hx
        rw [hx]
    · simp at hx

theorem mem_deriv0 {ar : F → ℕ} {S : State F} {l : Position} {f : F} {g : Goal F}
    (hg : g ∈ deriv ar ∅ S l f) :
    (g ∈ S ∧ l ∉ pos g.obligations) ∨
      ∃ G ∈ S, (∃ a ∈ G.obligations, a.pos = l) ∧ g = ⟨reduce ar G.obligations f l, G.announcement⟩ := by
  simp only [deriv, Finset.biUnion_empty, Finset.union_empty, Finset.mem_union,
    Finset.mem_filter, Finset.mem_image] at hg
  rcases hg with h | ⟨⟨G, ⟨hG, a, ha, hal, -⟩, rfl⟩, -⟩
  · exact Or.inl h
  · exact Or.inr ⟨G, hG, ⟨a, ha, hal⟩, rfl⟩

omit [DecidableEq F] in
theorem not_cmp_arg {q l : Position} (hq : Comparable q l → q = l) (hne : q ≠ l) (i : ℕ) :
    ¬ Comparable q (l ++ [i]) := by
  rintro (h | h)
  · rcases List.prefix_concat_iff.1 h with h | h
    · have e := hq (Or.inr (h ▸ List.prefix_append l [i]))
      rw [e] at h
      simp at h
    · exact hne (hq (Or.inl h))
  · exact hne (hq (Or.inr ((List.prefix_append l [i]).trans h)))

theorem xhyp_of_shyp (ar : F → ℕ) (Ls : Finset (Pat F)) {l : Position} (f : F) {S : State F}
    (hS : SHyp l S) : XHyp ar Ls l f (deriv ar ∅ S l f) where
  below := by
    intro g hg a ha
    rcases mem_deriv0 hg with ⟨hgS, -⟩ | ⟨G, hG, ⟨b, hb, hbl⟩, rfl⟩
    · exact hS.below g hgS a ha
    · rcases mem_reduce ha with ⟨ha, -⟩ | ⟨-, i, hi⟩
      · exact hS.below G hG a ha
      · rw [hi]
        exact (hbl ▸ hS.below G hG b hb).trans (List.prefix_append l [i])
  nonfresh := by
    intro g hg hfr
    obtain ⟨p, -, i, -, rfl⟩ := (mem_freshGoals ar Ls l f g).1 hfr
    rcases mem_deriv0 hg with ⟨hgS, -⟩ | ⟨G, hG, ⟨b, hb, hbl⟩, e⟩
    · have := hS.cmp _ hgS ⟨p, l ++ [i]⟩ (Finset.mem_singleton_self _)
        (Or.inr (List.prefix_append l [i]))
      simp at this
    · have h2 : G.announcement = ⟨p, l ++ [i]⟩ := (congrArg Goal.announcement e).symm
      have hp := hS.below G hG b hb
      rw [h2, hbl] at hp
      have := hp.length_le
      simp at this

theorem cmpHyp_of_shyp (ar : F → ℕ) {l : Position} (f : F) {S : State F} (hS : SHyp l S) :
    CmpHyp l (deriv ar ∅ S l f) := by
  intro g hg a ha i hc
  rcases mem_deriv0 hg with ⟨hgS, hl⟩ | ⟨G, hG, -, rfl⟩
  · exfalso
    have hne : a.pos ≠ l := fun e => hl ((mem_pos _ _).2 ⟨a, ha, e⟩)
    exact not_cmp_arg (hS.cmp g hgS a ha) hne i hc
  · rcases mem_reduce ha with ⟨ha', hne⟩ | ⟨-, j, hj⟩
    · exact absurd hc (not_cmp_arg (hS.cmp G hG a ha') hne i)
    · rw [hj] at hc ⊢
      rcases hc with h | h
      · exact h.eq_of_length (by simp)
      · exact (h.eq_of_length (by simp)).symm

/-- The positions of the goals of the derivative stay short. -/
theorem short_of_deriv (ar : F → ℕ) {l : Position} (f : F) {S : State F} (n : ℕ)
    (hS : ∀ G ∈ S, G.announcement.pos.length < n ∧ ∀ a ∈ G.obligations, a.pos.length < n) (hl : l.length + 1 < n) :
    ∀ g ∈ deriv ar ∅ S l f, g.announcement.pos.length < n ∧ ∀ a ∈ g.obligations, a.pos.length < n := by
  intro g hg
  rcases mem_deriv0 hg with ⟨hgS, -⟩ | ⟨G, hG, -, rfl⟩
  · exact hS g hgS
  · refine ⟨(hS G hG).1, fun a ha => ?_⟩
    rcases mem_reduce ha with ⟨ha, -⟩ | ⟨-, i, hi⟩
    · exact (hS G hG).2 a ha
    · rw [hi]; simpa using hl

end Generic

theorem mem_absGoals (gs : List MatchGoal) (G : Goal F) :
    G ∈ absGoals gs ↔ ∃ g ∈ gs, absGoal g = G := by
  simp [absGoals]

theorem mem_absGoal_obl (g : MatchGoal) (a : At F) :
    a ∈ (absGoal g).obligations ↔ ∃ mo ∈ g.obligations.val, absObl mo = a := by
  simp [absGoal]

theorem shyp_of_stepInv (ar : F → ℕ) (s : SAState) (h : StepInv ar s) :
    SHyp (toPos s.label) (absGoals s.match_goals.val) where
  below := by
    intro G hG a ha
    obtain ⟨g, hg, rfl⟩ := (mem_absGoals _ _).1 hG
    obtain ⟨mo, hmo, rfl⟩ := (mem_absGoal_obl _ _).1 ha
    exact h.below g hg mo hmo
  cmp := by
    intro G hG a ha hc
    obtain ⟨g, hg, rfl⟩ := (mem_absGoals _ _).1 hG
    obtain ⟨mo, hmo, rfl⟩ := (mem_absGoal_obl _ _).1 ha
    exact h.comparable_label g hg mo hmo hc.symm

/-! ### The outputs and the new goals -/

theorem ann_clone_ok (a : MatchAnnouncement) :
    ∃ a', merc_sabre.set_automaton.automaton.MatchAnnouncement.Insts.CoreCloneClone.clone a =
      ok a' ∧ absAnn a' = absAnn a ∧ a'.rule = a.rule ∧ toPos a'.position = toPos a.position := by
  obtain ⟨r, hr, hrv⟩ := rule_clone a.rule
  obtain ⟨p, hp, hpv⟩ := pos_clone_ok a.position
  have hrr : r = a.rule :=
    Result.ok_injective (hr.symm.trans (merc_sabre.rewrite_specification.Rule.clone_spec _))
  refine ⟨⟨r, p, a.symbols_seen⟩, ?_, ?_, hrr, by simp [toPos_eq, hpv]⟩
  · simp only [merc_sabre.set_automaton.automaton.MatchAnnouncement.Insts.CoreCloneClone.clone,
      hr, hp, Std.bind_ok, Std.lift]
  · simp [absAnn, hrv, toPos_eq, hpv]

/-- The first loop of `derive_transition` copies the announcements of the completed goals. -/
theorem outputs_loop_ok (d : merc_sabre.set_automaton.automaton.Derivative) :
    ∃ o, merc_sabre.set_automaton.automaton.State.derive_transition_loop0 d
        (alloc.vec.Vec.new MatchAnnouncement) 0#usize = ok (d.unchanged, d.reduced, o) ∧
      o.val.map (absAnn) = d.completed.val.map (fun g => absAnn g.announcement) ∧
      o.val.map (fun a => (a.rule, toPos a.position)) = d.completed.val.map ruleAnn := by
  obtain ⟨⟨a, b, o⟩, h, rfl, rfl, ho, hor⟩ := exists_ok_of_spec (m :=
    merc_sabre.set_automaton.automaton.State.derive_transition_loop0 d
      (alloc.vec.Vec.new MatchAnnouncement) 0#usize)
    (p := fun t => t.1 = d.unchanged ∧ t.2.1 = d.reduced ∧
      t.2.2.val.map (absAnn) = d.completed.val.map (fun g => absAnn g.announcement) ∧
      t.2.2.val.map (fun a => (a.rule, toPos a.position)) = d.completed.val.map ruleAnn) (by
    unfold merc_sabre.set_automaton.automaton.State.derive_transition_loop0
    apply loop.spec_decr_nat
      (fun (p : alloc.vec.Vec MatchAnnouncement × Std.Usize) => d.completed.val.length - p.2.val)
      (fun p => p.2.val ≤ d.completed.val.length ∧
        p.1.val.map (absAnn) = (d.completed.val.take p.2.val).map (fun g => absAnn g.announcement) ∧
        p.1.val.map (fun a => (a.rule, toPos a.position)) =
          (d.completed.val.take p.2.val).map ruleAnn)
    · rintro ⟨o, i⟩ ⟨hle, ho, hor⟩
      dsimp only at hle ho hor
      unfold merc_sabre.set_automaton.automaton.State.derive_transition_loop0.body
      have hmax := d.completed.property
      by_cases h : i.val < d.completed.val.length
      · obtain ⟨j, hj, hjv⟩ := usize_succ_ok i (by scalar_tac)
        obtain ⟨a', ha', habs, hrule, hpos⟩ := ann_clone_ok (d.completed.val[i.val]).announcement
        have hlen : o.val.length < Std.Usize.max := by
          have := congrArg List.length ho
          simp only [List.length_map, List.length_take] at this
          scalar_tac
        obtain ⟨o', ho', hov⟩ := push_ok o a' hlen
        simp only [(vec_len_lt _ _).2 h, ite_true, vec_index_ok _ _ h, Std.bind_ok, ha', ho', hj,
          WP.spec_ok]
        refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
        · rw [hjv, hov, List.map_append, ho, List.take_succ_eq_append_getElem h, List.map_append]
          simp only [List.map_cons, List.map_nil, habs]
        · rw [hjv, hov, List.map_append, hor, List.take_succ_eq_append_getElem h, List.map_append]
          simp only [List.map_cons, List.map_nil, ruleAnn, hrule, hpos]
      · have h' : ¬ i < alloc.vec.Vec.len d.completed := fun h'' => h ((vec_len_lt _ _).1 h'')
        simp only [h', ite_false, WP.spec_ok]
        refine ⟨by trivial, by trivial, ?_, ?_⟩
        · rw [ho, show i.val = d.completed.val.length by omega, List.take_length]
        · rw [hor, show i.val = d.completed.val.length by omega, List.take_length]
    · exact ⟨by simp, by simp [alloc.vec.Vec.new], by simp [alloc.vec.Vec.new]⟩)
  exact ⟨o, h, ho, hor⟩

/-- The second loop of `derive_transition` appends copies of the reduced goals to the unchanged
ones. -/
theorem newgoals_loop_ok (v nm : alloc.vec.Vec MatchGoal)
    (hlen : nm.val.length + v.val.length ≤ Std.Usize.max) :
    ∃ nm', merc_sabre.set_automaton.automaton.State.derive_transition_loop1 v nm 0#usize =
      ok nm' ∧ List.Forall₂ (GoalClone) (nm.val ++ v.val) nm'.val := by
  apply exists_ok_of_spec
  unfold merc_sabre.set_automaton.automaton.State.derive_transition_loop1
  apply loop.spec_decr_nat
    (fun (p : alloc.vec.Vec MatchGoal × Std.Usize) => v.val.length - p.2.val)
    (fun p => p.2.val ≤ v.val.length ∧
      List.Forall₂ (GoalClone) (nm.val ++ v.val.take p.2.val) p.1.val)
  · rintro ⟨acc, i⟩ ⟨hle, hacc⟩
    dsimp only at hle hacc
    unfold merc_sabre.set_automaton.automaton.State.derive_transition_loop1.body
    have hmax := v.property
    by_cases h : i.val < v.val.length
    · obtain ⟨j, hj, hjv⟩ := usize_succ_ok i (by scalar_tac)
      obtain ⟨g', hg', hR, hann, hidx, -, hrule⟩ := goal_clone_ok v.val[i.val]
      have hlacc : acc.val.length < Std.Usize.max := by
        have := hacc.length_eq
        simp only [List.length_append, List.length_take] at this
        omega
      obtain ⟨acc', hacc', haccv⟩ := push_ok acc g' hlacc
      simp only [(vec_len_lt _ _).2 h, ite_true, vec_index_ok _ _ h, Std.bind_ok, hg', hacc', hj,
        WP.spec_ok]
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [hjv, haccv, List.take_succ_eq_append_getElem h, ← List.append_assoc]
      exact List.rel_append hacc (List.Forall₂.cons ⟨hR, hann, hidx, hrule⟩ List.Forall₂.nil)
    · have h' : ¬ i < alloc.vec.Vec.len v := fun h'' => h ((vec_len_lt _ _).1 h'')
      simp only [h', ite_false, WP.spec_ok]
      rw [show i.val = v.val.length by omega, List.take_length] at hacc
      exact hacc
  · refine ⟨by simp, ?_⟩
    show List.Forall₂ _ (nm.val ++ v.val.take 0) nm.val
    simp only [List.take_zero, List.append_nil]
    exact List.forall₂_same.2 fun g _ =>
      (⟨List.forall₂_same.2 fun mo _ => ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩ : GoalClone g g)

/-- The final sort of `derive_transition` permutes the destinations. -/
theorem sort_dests_ok (s : Slice (DataPosition × GoalsOrInitial)) :
    ∃ s1, core.slice.Slice.sort_unstable_by
      merc_sabre.set_automaton.automaton.State.derive_transition.closure.Insts.CoreOpsFunctionFnMutPairShared3PairDataPositionGoalsOrInitialShared4PairDataPositionGoalsOrInitialOrdering
      s () = ok s1 ∧ List.Perm s1.val s.val := by
  obtain ⟨s1, h1, h2, -⟩ := core.slice.Slice.sort_unstable_by_spec
    merc_sabre.set_automaton.automaton.State.derive_transition.closure.Insts.CoreOpsFunctionFnMutPairShared3PairDataPositionGoalsOrInitialShared4PairDataPositionGoalsOrInitialOrdering
    s () (fun a b => compare (toPos a.1) (toPos b.1)) (fun a _ b _ => by
      obtain ⟨a1, a2⟩ := a
      obtain ⟨b1, b2⟩ := b
      simp only [merc_sabre.set_automaton.automaton.State.derive_transition.closure.Insts.CoreOpsFunctionFnMutPairShared3PairDataPositionGoalsOrInitialShared4PairDataPositionGoalsOrInitialOrdering.call_mut,
        merc_sabre.utilities.data_position.DataPosition.Insts.CoreCmpOrd.cmp,
        merc_sabre.utilities.position.ExplicitPosition.Insts.CoreCmpOrd.cmp,
        smallvec.SmallVec.cmp_usize_spec, Std.bind_ok, toPos]
      rfl)
    ⟨fun _ _ => Std.OrientedCmp.gt_iff_lt, fun _ _ _ => Std.TransCmp.le_trans⟩
  exact ⟨s1, h1, h2⟩

/-! ### Assembling `build_set_automaton_destinations` -/

theorem goalBounded_of_clone {g g' : MatchGoal} (h : GoalClone g g') (hb : GoalBounded g) :
    GoalBounded g' := by
  unfold GoalBounded at hb ⊢
  refine ⟨?_, fun mo' hmo' => ?_⟩
  · show (idx g'.announcement.position).length < Std.Usize.max
    rw [h.2.2.1]
    exact hb.1
  · obtain ⟨mo, hmo, hs⟩ := forall₂_right h.1 hmo'
    show (idx mo'.position).length < Std.Usize.max
    rw [hs.2.1]
    exact hb.2 mo hmo

theorem forall₂_map_eq {α β γ : Type} {R : α → β → Prop} {f : α → γ} {g : β → γ} {l1 : List α}
    {l2 : List β} (h : List.Forall₂ R l1 l2) (hfg : ∀ a b, R a b → f a = g b) :
    l1.map f = l2.map g := by
  induction h with
  | nil => rfl
  | cons hr _ ih => simp only [List.map_cons, hfg _ _ hr, ih]

theorem sum_le_flatMap {β : Type} (w : β → ℕ) (parts : List (alloc.vec.Vec β))
    {P : alloc.vec.Vec β} (hP : P ∈ parts) :
    (P.val.map w).sum ≤ ((parts.flatMap (·.val)).map w).sum := by
  induction parts with
  | nil => simp at hP
  | cons Q rest ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append]
    rcases List.mem_cons.1 hP with rfl | h
    · omega
    · have := ih h; omega

theorem length_le_flatMap {β : Type} (parts : List (alloc.vec.Vec β))
    {P : alloc.vec.Vec β} (hP : P ∈ parts) : P.val.length ≤ (parts.flatMap (·.val)).length := by
  induction parts with
  | nil => simp at hP
  | cons Q rest ih =>
    simp only [List.flatMap_cons, List.length_append]
    rcases List.mem_cons.1 hP with rfl | h
    · omega
    · have := ih h; omega

theorem parts_length_le {β : Type} (parts : List (alloc.vec.Vec β))
    (hne : ∀ P ∈ parts, P.val ≠ []) : parts.length ≤ (parts.flatMap (·.val)).length := by
  induction parts with
  | nil => simp
  | cons Q rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    obtain ⟨a, t, ht⟩ := List.exists_cons_of_ne_nil (hne Q List.mem_cons_self)
    have h2 := ih fun P hP => hne P (List.mem_cons_of_mem _ hP)
    rw [ht]
    simp only [List.length_cons]
    omega

theorem mem_oblPos_iff (P : List MatchGoal) (q : Position) :
    q ∈ oblPos P ↔ ∃ G ∈ absGoals P, q ∈ pos G.obligations := by
  simp only [oblPos, List.mem_flatMap, List.mem_map, mem_absGoals, mem_pos]
  constructor
  · rintro ⟨g, hg, mo, hmo, rfl⟩
    exact ⟨absGoal g, ⟨g, hg, rfl⟩, absObl mo, (mem_absGoal_obl g _).2 ⟨mo, hmo, rfl⟩, rfl⟩
  · rintro ⟨G, ⟨g, hg, rfl⟩, a, ha, rfl⟩
    obtain ⟨mo, hmo, rfl⟩ := (mem_absGoal_obl g a).1 ha
    exact ⟨g, hg, mo, hmo, rfl⟩

theorem oblPos_sub (P : List MatchGoal) (q : Position) (h : q ∈ oblPos P) :
    q ∈ goalPositions P := by
  simp only [oblPos, goalPositions, List.mem_flatMap, List.mem_toFinset, List.mem_cons,
    List.mem_map] at h ⊢
  obtain ⟨g, hg, mo, hmo, rfl⟩ := h
  exact ⟨g, hg, Or.inr ⟨mo, hmo, rfl⟩⟩

/-- The greatest common prefix of the positions of a part is the `gcp` of its announcements,
when the obligations are below the announcements. -/
theorem gcp_goalPositions (P : List MatchGoal) (hne : P ≠ [])
    (hbelow : ∀ G ∈ absGoals P, ∀ a ∈ G.obligations, G.announcement.pos <+: a.pos) :
    Position.gcp (goalPositions P) = gcpOf (absGoals P) := by
  obtain ⟨g0, hg0⟩ := List.exists_mem_of_ne_nil P hne
  have hposMA : ∀ q, q ∈ posMA (absGoals P) ↔ ∃ g ∈ P, toPos g.announcement.position = q := by
    intro q
    simp only [posMA, Finset.mem_image, mem_absGoals]
    constructor
    · rintro ⟨G, ⟨g, hg, rfl⟩, rfl⟩
      exact ⟨g, hg, rfl⟩
    · rintro ⟨g, hg, rfl⟩
      exact ⟨absGoal g, ⟨g, hg, rfl⟩, rfl⟩
  have hm0 : toPos g0.announcement.position ∈ posMA (absGoals P) := (hposMA _).2 ⟨g0, hg0, rfl⟩
  unfold gcpOf
  apply gcp_eq_of (goalPositions_mem_ann hg0)
  · intro q hq
    simp only [goalPositions, List.mem_toFinset, List.mem_flatMap, List.mem_cons,
      List.mem_map] at hq
    obtain ⟨g, hg, rfl | ⟨mo, hmo, rfl⟩⟩ := hq
    · exact (gcp_spec hm0).1 _ ((hposMA _).2 ⟨g, hg, rfl⟩)
    · refine ((gcp_spec hm0).1 _ ((hposMA _).2 ⟨g, hg, rfl⟩)).trans ?_
      exact hbelow (absGoal g) ((mem_absGoals _ _).2 ⟨g, hg, rfl⟩) (absObl mo)
        ((mem_absGoal_obl g _).2 ⟨mo, hmo, rfl⟩)
  · intro d hd
    exact (gcp_spec hm0).2 d fun q hq => by
      obtain ⟨g, hg, rfl⟩ := (hposMA q).1 hq
      exact hd _ (goalPositions_mem_ann hg)

/-- A goal related to a member of a class is in that class's class. -/
theorem class_eq_of_ann {X K : State F} (hK : K ∈ classesBy AnnCmp X) {G G' : Goal F}
    (hG : G ∈ K) (hG' : G' ∈ X) (d : AnnCmp G G') : K = classOfBy AnnCmp X G' := by
  obtain ⟨G0, hG0, rfl⟩ := Finset.mem_image.1 hK
  exact (classOf_eq_of_mem annCmp_symm hG0 (classOf_closed hG0 hG hG' d)).symm

/-- Every `AnnCmp` equivalence class has a goal whose announcement position equals the class's `gcp`. -/
theorem gcpOf_mem_posMA_of_annCmp {X K : State F} (hK : K ∈ classesBy AnnCmp X) :
    gcpOf K ∈ posMA K := by
  obtain ⟨g0, hg0, rfl⟩ := Finset.mem_image.1 hK
  have hne : (classOfBy AnnCmp X g0).Nonempty := ⟨g0, self_mem_classOf X g0⟩
  obtain ⟨gm, hgm, hmin⟩ := Finset.exists_min_image _ (fun g : Goal F => g.announcement.pos.length) hne
  have hgmX : gm ∈ X := classOf_subset hg0 hgm
  have hcl : classOfBy AnnCmp X g0 = classOfBy AnnCmp X gm :=
    (classOf_eq_of_mem annCmp_symm hg0 hgm).symm
  have hpre : ∀ h ∈ classOfBy AnnCmp X g0, gm.announcement.pos <+: h.announcement.pos := by
    intro h hh
    rw [hcl] at hh
    have hrch : Rch AnnCmp X gm h := rch_of_mem hh
    induction hrch with
    | refl => exact List.prefix_refl _
    | @tail u v hru hstep ih =>
      have hu : u ∈ classOfBy AnnCmp X gm := by
        clear ih hstep
        induction hru with
        | refl => exact self_mem_classOf X gm
        | @tail _ _ _ hs ihu => exact classOf_closed hgmX ihu hs.2 hs.1
      have hv : v ∈ classOfBy AnnCmp X g0 := by
        rw [hcl]
        exact classOf_closed hgmX hu hstep.2 hstep.1
      rcases hstep.1 with h1 | h2
      · exact (ih hu).trans h1
      · rcases cmp_of_prefix (ih hu) h2 with h3 | h3
        · exact h3
        · exact h3.eq_of_length (Nat.le_antisymm h3.length_le (hmin v hv)) ▸ List.prefix_refl _
  have hm : gm.announcement.pos ∈ posMA (classOfBy AnnCmp X g0) := Finset.mem_image_of_mem _ hgm
  have heq : gcpOf (classOfBy AnnCmp X g0) = gm.announcement.pos := by
    unfold gcpOf
    apply gcp_eq_of hm
    · intro q hq
      obtain ⟨h, hh, rfl⟩ := Finset.mem_image.1 hq
      exact hpre h hh
    · intro d hd
      exact hd _ hm
  rw [heq]
  exact hm

/-- Distinct `AnnCmp` classes have distinct `gcp`s. -/
theorem gcpOf_ne_of_ne_annCmp {X K₁ K₂ : State F} (h1 : K₁ ∈ classesBy AnnCmp X)
    (h2 : K₂ ∈ classesBy AnnCmp X) (hne : K₁ ≠ K₂) : gcpOf K₁ ≠ gcpOf K₂ := by
  intro heq
  obtain ⟨g1, hg1, h1p⟩ := Finset.mem_image.1 (gcpOf_mem_posMA_of_annCmp h1)
  obtain ⟨g2, hg2, h2p⟩ := Finset.mem_image.1 (gcpOf_mem_posMA_of_annCmp h2)
  have hg2X : g2 ∈ X := by
    obtain ⟨g0, hg0, rfl⟩ := Finset.mem_image.1 h2
    exact classOf_subset hg0 hg2
  have d : AnnCmp g1 g2 := Or.inl (by rw [h1p, heq, ← h2p])
  have e1 := class_eq_of_ann h1 hg1 hg2X d
  have e2 := class_eq_of_ann h2 hg2 hg2X (Or.inl (List.prefix_refl _))
  exact hne (e1.trans e2.symm)

/-- The fresh goals of a part, shortened: what `add_fresh_match_goals` adds to it. -/
theorem freshAt_short (ar : F → ℕ) (Ls : Finset (Pat F)) (l : Position) (f : F)
    (P : List MatchGoal) (c : Position) :
    shortenState c (freshAt ar Ls l f (absGoals P)) =
      ((Finset.range (ar f + 1)).filter fun j => 1 ≤ j ∧ l ++ [j] ∈ oblPos P).biUnion
        fun j => freshI Ls ((l ++ [j]).drop c.length) := by
  ext h
  simp only [shortenState_eq, freshAt, Finset.mem_image, Finset.mem_filter, Finset.mem_biUnion,
    Finset.mem_range, freshI]
  constructor
  · rintro ⟨h0, ⟨hfr, g, hg, hq⟩, rfl⟩
    obtain ⟨p, hp, i, hi, rfl⟩ := (mem_freshGoals ar Ls l f _).1 hfr
    simp only [argPos, Finset.mem_image, Finset.mem_range] at hi
    obtain ⟨a, ha, rfl⟩ := hi
    refine ⟨a + 1, ⟨by omega, by omega, (mem_oblPos_iff _ _).2 ⟨g, hg, hq⟩⟩, p, hp, ?_⟩
    simp [shortG, shorten]
  · rintro ⟨j, ⟨hj, hj1, hjo⟩, p, hp, rfl⟩
    obtain ⟨g, hg, hq⟩ := (mem_oblPos_iff _ _).1 hjo
    refine ⟨⟨{⟨p, l ++ [j]⟩}, ⟨p, l ++ [j]⟩⟩,
      ⟨(mem_freshGoals ar Ls l f _).2 ⟨p, hp, j, ?_, rfl⟩, g, hg, hq⟩, ?_⟩
    · simp only [argPos, Finset.mem_image, Finset.mem_range]
      exact ⟨j - 1, by omega, by omega⟩
    · simp [shortG, shorten]

/-! ### `build_set_automaton_destinations` -/

/-- At every argument position `l.j`, the destinations hold the initial state or, for every rule,
a fresh goal of that rule announced at `l.j` (relative to the destination's position). -/
def FreshRules (rules : List Rule) (l : Position) (arity : ℕ)
    (ds : List (DataPosition × GoalsOrInitial)) : Prop :=
  ∀ j, 1 ≤ j → j ≤ arity →
    (∃ d ∈ ds, d.2 = .InitialState ∧ toPos d.1 = l ++ [j]) ∨
    ∃ d ∈ ds, ∃ gs, d.2 = .Goals gs ∧ ∀ r ∈ rules, ∃ g ∈ gs.val, g.announcement.rule = r ∧
      toPos d.1 ++ toPos g.announcement.position = l ++ [j] ∧
      g.obligations.val.map (fun mo => (mo.pattern, toPos mo.position)) =
        [(r.lhs, toPos g.announcement.position)]

theorem freshRules_perm {rules : List Rule} {l : Position} {arity : ℕ}
    {ds ds' : List (DataPosition × GoalsOrInitial)} (h : ds.Perm ds')
    (hf : FreshRules rules l arity ds) : FreshRules rules l arity ds' := by
  intro j h1 h2
  rcases hf j h1 h2 with ⟨d, hd, h3⟩ | ⟨d, hd, h3⟩
  · exact Or.inl ⟨d, h.subset hd, h3⟩
  · exact Or.inr ⟨d, h.subset hd, h3⟩

/-- Every goal of a destination is a fresh goal of one of `rules` at an argument position `l.j`,
or keeps the rule of a goal of `goals` announced at the same position. -/
def GoalRules (goals : List MatchGoal) (rules : List Rule) (l : Position) (arity : ℕ)
    (ds : List (DataPosition × GoalsOrInitial)) : Prop :=
  ∀ d ∈ ds, ∀ gs, d.2 = .Goals gs → ∀ g ∈ gs.val,
    (g.announcement.rule ∈ rules ∧ ∃ j, 1 ≤ j ∧ j ≤ arity ∧
      toPos d.1 ++ toPos g.announcement.position = l ++ [j]) ∨
    ∃ g0 ∈ goals, g.announcement.rule = g0.announcement.rule ∧
      toPos d.1 ++ toPos g.announcement.position = toPos g0.announcement.position

theorem goalRules_perm {goals : List MatchGoal} {rules : List Rule} {l : Position} {arity : ℕ}
    {ds ds' : List (DataPosition × GoalsOrInitial)} (h : ds.Perm ds')
    (hf : GoalRules goals rules l arity ds) : GoalRules goals rules l arity ds' :=
  fun d hd => hf d (h.symm.subset hd)

/-- Stronger version of `GoalRules` that also tracks obligation patterns/positions and guarantees
every `Goals gs` destination has a root goal (`toPos g.announcement.position = []`). -/
def DestGood (goals : List MatchGoal) (rules : List Rule) (l : Position) (arity : ℕ)
    (ds : List (DataPosition × GoalsOrInitial)) : Prop :=
  ∀ d ∈ ds, ∀ gs, d.2 = .Goals gs →
    (∃ g ∈ gs.val, toPos g.announcement.position = []) ∧
    ∀ g ∈ gs.val,
      (g.announcement.rule ∈ rules ∧ ∃ j, 1 ≤ j ∧ j ≤ arity ∧
        toPos d.1 ++ toPos g.announcement.position = l ++ [j] ∧
        g.obligations.val.map (fun mo => (mo.pattern, toPos mo.position)) =
          [(g.announcement.rule.lhs, toPos g.announcement.position)]) ∨
      ∃ g0 ∈ goals, g.announcement.rule = g0.announcement.rule ∧
        toPos d.1 ++ toPos g.announcement.position = toPos g0.announcement.position ∧
        g.obligations.val.map (fun mo => (mo.pattern, toPos mo.position)) =
          g0.obligations.val.map (fun mo => (mo.pattern, (toPos mo.position).drop (toPos d.1).length)) ∧
        (∀ mo ∈ g0.obligations.val, toPos d.1 <+: toPos mo.position)

theorem destGood_perm {goals : List MatchGoal} {rules : List Rule} {l : Position} {arity : ℕ}
    {ds ds' : List (DataPosition × GoalsOrInitial)} (h : ds.Perm ds')
    (hf : DestGood goals rules l arity ds) : DestGood goals rules l arity ds' :=
  fun d hd => hf d (h.symm.subset hd)

/-- Every goal of `goals` survives (shortened by `d.1`) into some `Goals gs` destination of `ds`. -/
def DestComplete (goals : List MatchGoal) (ds : List (DataPosition × GoalsOrInitial)) : Prop :=
  ∀ g0 ∈ goals, ∃ d ∈ ds, ∃ gs, d.2 = .Goals gs ∧ ∃ g ∈ gs.val,
    g.announcement.rule = g0.announcement.rule ∧
    toPos d.1 ++ toPos g.announcement.position = toPos g0.announcement.position ∧
    g.obligations.val.map (fun mo => (mo.pattern, toPos mo.position)) =
      g0.obligations.val.map (fun mo => (mo.pattern, (toPos mo.position).drop (toPos d.1).length))

theorem destComplete_perm {goals : List MatchGoal}
    {ds ds' : List (DataPosition × GoalsOrInitial)} (h : ds.Perm ds')
    (hf : DestComplete goals ds) : DestComplete goals ds' := fun g0 hg0 => by
  obtain ⟨d, hd, gs, hgs, g, hg, h1, h2, h3⟩ := hf g0 hg0
  exact ⟨d, h.subset hd, gs, hgs, g, hg, h1, h2, h3⟩

/-- **`build_set_automaton_destinations`** computes `mercDests` of its goals, and its fresh goals carry every rule. (Blueprint: to be
split into `partition`, the loop over the partitions and `add_fresh_match_goals`.) -/
theorem build_destinations_ok (ar : F → ℕ) (f : F) (label : DataPosition) (arity : Std.Usize)
    (rules : Slice Rule) (nmg : alloc.vec.Vec MatchGoal) (har : arity.val = ar f)
    (hX : XHyp ar (patterns rules.val) (toPos label) f (absGoals nmg.val))
    (hcmp : CmpHyp (toPos label) (absGoals nmg.val))
    (hne : ∀ g ∈ nmg.val, g.obligations.val ≠ [])
    (hb : ∀ g ∈ nmg.val, GoalBounded g) (hlab : (toPos label).length + 1 < Std.Usize.max)
    (hsize : (nmg.val.map fun g => g.obligations.val.length).sum + nmg.val.length +
      arity.val * (rules.val.length + 1) + 1 < Std.Usize.max) :
    ∃ dests, merc_sabre.set_automaton.automaton.State.build_set_automaton_destinations label
        arity rules nmg (alloc.vec.Vec.new (DataPosition × GoalsOrInitial)) = ok dests ∧
      (dests.val.map (absDest (patterns rules.val))).toFinset =
        mercDests ar (patterns rules.val) (toPos label) f (absGoals nmg.val) ∧
      FreshRules rules.val (toPos label) arity.val dests.val ∧
      GoalRules nmg.val rules.val (toPos label) arity.val dests.val ∧
      (dests.val.map (toPos ·.1)).Nodup ∧
      DestGood nmg.val rules.val (toPos label) arity.val dests.val ∧
      DestComplete nmg.val dests.val := by
  have hw : arity.val * (rules.val.length + 1) = arity.val * rules.val.length + arity.val := by
    ring
  obtain ⟨parts, hpart, hP⟩ := partition_ok nmg hb
  obtain ⟨L, hLp, hLQ⟩ := hP.clone
  -- the parts are copies of the goals
  have hcl : ∀ P ∈ parts.val, ∀ g' ∈ P.val, ∃ g ∈ nmg.val, GoalClone g g' := by
    intro P hP' g' hg'
    obtain ⟨g, hg, hc⟩ := forall₂_right hLQ (List.mem_flatMap.2 ⟨P, hP', hg'⟩)
    exact ⟨g, hLp.subset hg, hc⟩
  have hPX : ∀ P ∈ parts.val, ∀ G ∈ absGoals P.val, G ∈ absGoals nmg.val := by
    intro P hP' G hG
    obtain ⟨g', hg', rfl⟩ := (mem_absGoals _ _).1 hG
    obtain ⟨g, hg, hc⟩ := hcl P hP' g' hg'
    exact (mem_absGoals _ _).2 ⟨g, hg, (absGoal_of_goalClone hc).symm⟩
  have hXP : ∀ G ∈ absGoals nmg.val, ∃ P ∈ parts.val, G ∈ absGoals P.val := by
    intro G hG
    obtain ⟨g, hg, rfl⟩ := (mem_absGoals _ _).1 hG
    obtain ⟨g', hg', hc⟩ := forall₂_left hLQ (hLp.symm.subset hg)
    obtain ⟨P, hP', hg'P⟩ := List.mem_flatMap.1 hg'
    exact ⟨P, hP', (mem_absGoals _ _).2 ⟨g', hg'P, absGoal_of_goalClone hc⟩⟩
  have hbP : ∀ P ∈ parts.val, ∀ g ∈ P.val, GoalBounded g := fun P hP' g' hg' => by
    obtain ⟨g, hg, hc⟩ := hcl P hP' g' hg'
    exact goalBounded_of_clone hc (hb g hg)
  -- sizes
  have hsumQ : ((parts.val.flatMap (·.val)).map fun g : MatchGoal => g.obligations.val.length).sum =
      (nmg.val.map fun g : MatchGoal => g.obligations.val.length).sum := by
    rw [← forall₂_map_eq (f := fun g : MatchGoal => g.obligations.val.length)
      (g := fun g : MatchGoal => g.obligations.val.length) hLQ (fun a b h => h.1.length_eq)]
    exact (hLp.map _).sum_eq
  have hlenQ : (parts.val.flatMap (·.val)).length = nmg.val.length :=
    hLQ.length_eq.symm.trans hLp.length_eq
  have hsz : ∀ P ∈ parts.val, (P.val.map fun g => g.obligations.val.length).sum ≤
      Std.Usize.max := fun P hP' => by
    have := sum_le_flatMap (fun g : MatchGoal => g.obligations.val.length) parts.val hP'
    exact (this.trans_eq hsumQ).trans (by omega)
  have hPlen : ∀ P ∈ parts.val, P.val.length ≤ nmg.val.length := fun P hP' => by
    have := length_le_flatMap parts.val hP'
    omega
  have hnp : parts.val.length ≤ nmg.val.length := hlenQ ▸ parts_length_le parts.val hP.ne
  -- the loop over the parts
  obtain ⟨d0, opp, gl, hloop, hd0, hopp, hgl, hk⟩ := parts_loop_ok parts hP.ne hbP hsz
  have hoppk : ∀ k (h : k < parts.val.length), oppPos opp.val k = oblPos parts.val[k].val := by
    intro k h
    obtain ⟨e, op, len, -, hop, -, gs, -, -, -, -, -, hopv, -⟩ := hk k h
    simp [oppPos, hop, hopv]
  have hoppn : ∀ k, parts.val.length ≤ k → oppPos opp.val k = [] := by
    intro k h
    simp [oppPos, List.getElem?_eq_none (by omega : opp.val.length ≤ k)]
  have hglv : ∀ k (h : k < parts.val.length), (gl.val[k]?.map (·.val)).getD 0 =
      (Position.gcp (goalPositions parts.val[k].val)).length := by
    intro k h
    obtain ⟨e, op, len, -, -, hlen, gs, -, he1, hl1, -⟩ := hk k h
    simp [hlen, hl1, he1]
  have hgcpP : ∀ k (h : k < parts.val.length), Position.gcp (goalPositions parts.val[k].val) =
      gcpOf (absGoals parts.val[k].val) := fun k h =>
    gcp_goalPositions _ (hP.ne _ (List.getElem_mem h))
      (fun G hG a ha => hX.below G (hPX _ (List.getElem_mem h) G hG) a ha)
  have hclass : ∀ k (h : k < parts.val.length),
      absGoals parts.val[k].val ∈ classesBy AnnCmp (absGoals nmg.val) := by
    intro k h
    rw [← hP.classes]
    simp only [List.mem_toFinset, List.mem_map]
    exact ⟨_, List.getElem_mem h, rfl⟩
  -- the hypotheses of `add_fresh_match_goals`
  have hg0 : ∀ k < d0.val.length, ∃ e0 gs0, d0.val[k]? = some e0 ∧ e0.2 = .Goals gs0 ∧
      gs0.val.length + arity.val * rules.val.length ≤ Std.Usize.max := by
    intro k hk'
    obtain ⟨e, op, len, he, -, -, gs, he2, -, -, -, hgsl, -⟩ := hk k (by omega)
    have := hPlen _ (List.getElem_mem (by omega : k < parts.val.length))
    exact ⟨e, gs, he, he2, by omega⟩
  have hbq : ∀ w ∈ opp.val, ∀ q ∈ w.val, Bounded q := by
    intro w hw' q hq
    obtain ⟨k, hk', rfl⟩ := List.getElem_of_mem hw'
    have hkn : k < parts.val.length := by omega
    have hq' : toPos q ∈ oblPos parts.val[k].val := by
      rw [← hoppk k hkn, oppPos_of_lt _ _ hk']
      exact List.mem_map_of_mem hq
    simp only [oblPos, List.mem_flatMap, List.mem_map] at hq'
    obtain ⟨g, hg, mo, hmo, he⟩ := hq'
    rw [bounded_iff, ← he, ← bounded_iff]
    exact (hbP _ (List.getElem_mem hkn) g hg).2 mo hmo
  have hcmp' : ∀ k j, ∀ q ∈ oppPos opp.val k, Comparable (toPos label ++ [j]) q →
      q = toPos label ++ [j] := by
    intro k j q hq hc
    by_cases hkn : k < parts.val.length
    · rw [hoppk k hkn] at hq
      obtain ⟨G, hG, hqG⟩ := (mem_oblPos_iff _ _).1 hq
      obtain ⟨a, ha, rfl⟩ := (mem_pos _ _).1 hqG
      exact hcmp G (hPX _ (List.getElem_mem hkn) G hG) a ha j (Or.symm hc)
    · rw [hoppn k (by omega)] at hq
      simp at hq
  have huniq : ∀ k k' j, k < d0.val.length → k' < d0.val.length →
      toPos label ++ [j] ∈ oppPos opp.val k → toPos label ++ [j] ∈ oppPos opp.val k' →
      k = k' := by
    intro k k' j hk1 hk2 h1 h2
    rw [hd0] at hk1 hk2
    rw [hoppk k hk1] at h1
    rw [hoppk k' hk2] at h2
    obtain ⟨G, hG, hqG⟩ := (mem_oblPos_iff _ _).1 h1
    obtain ⟨G', hG', hqG'⟩ := (mem_oblPos_iff _ _).1 h2
    have hGX := hPX _ (List.getElem_mem hk1) G hG
    have hGX' := hPX _ (List.getElem_mem hk2) G' hG'
    have d : AnnCmp G G' := annCmp_of_shared hX hGX hGX' hqG hqG'
    have e1 := class_eq_of_ann (hclass k hk1) hG hGX' d
    have e2 := class_eq_of_ann (hclass k' hk2) hG' hGX' (Or.inl (List.prefix_refl _))
    have hmap : (parts.val.map fun P => absGoals P.val)[k]'(by simpa using hk1) =
        (parts.val.map fun P => absGoals P.val)[k']'(by simpa using hk2) := by
      simp only [List.getElem_map]
      rw [e1, e2]
    exact hP.nodup.getElem_inj_iff.1 hmap
  have hglk : ∀ k j (hk : k < gl.val.length), toPos label ++ [j] ∈ oppPos opp.val k →
      (gl.val[k]).val ≤ (toPos label).length + 1 := by
    intro k j hkg h1
    have hkn : k < parts.val.length := by omega
    rw [hoppk k hkn] at h1
    have hg := hglv k hkn
    rw [List.getElem?_eq_getElem hkg] at hg
    simp only [Option.map_some, Option.getD_some] at hg
    rw [hg]
    have := ((gcp_spec (oblPos_sub _ _ h1)).1 _ (oblPos_sub _ _ h1)).length_le
    simpa using this
  have hdo : (alloc.vec.Vec.deref opp).val = opp.val := by simp [alloc.vec.Vec.deref]
  have hdg : (alloc.vec.Vec.deref gl).val = gl.val := by simp [alloc.vec.Vec.deref]
  obtain ⟨dests, hadd, hF⟩ := add_fresh_ok label arity rules (alloc.vec.Vec.deref opp)
    (alloc.vec.Vec.deref gl) d0 (by rw [hdo]; omega) (by rw [hdg]; omega) hg0
    (by rw [hdo]; exact hbq) (by rw [hdo]; exact hcmp') (by rw [hdo]; exact huniq)
    (by
      intro k j hkg h1
      have hkg' : k < gl.val.length := by rw [← hdg]; exact hkg
      have e : (alloc.vec.Vec.deref gl).val[k] = gl.val[k] := by simp [hdg]
      rw [e]
      exact hglk k j hkg' (by rw [← hdo]; exact h1))
    hlab (by omega) (by omega)
  have hF' : FInv rules.val opp.val gl.val (toPos label) arity.val d0.val dests.val
      (arity.val + 1) := by rw [← hdo, ← hdg]; exact hF
  have hFR : FreshRules rules.val (toPos label) arity.val dests.val := by
    obtain ⟨-, -, -, hdrop, hkeep, hfr, -⟩ := hF'
    intro j hj1 hja
    by_cases hjm : j ∈ missL opp.val (toPos label) (arity.val + 1)
    · obtain ⟨e, he, hej1, hej2⟩ := forall₂_right hdrop hjm
      exact Or.inl ⟨e, List.mem_of_mem_drop he, hej2, hej1⟩
    · have hmb : missB opp.val (toPos label) j = false := by
        by_contra hc
        apply hjm
        simp only [missL, List.mem_filter, List.mem_range'_1, Nat.add_sub_cancel]
        exact ⟨⟨hj1, by omega⟩, by simpa using hc⟩
      obtain ⟨k, hk', hkq⟩ : ∃ k < opp.val.length, toPos label ++ [j] ∈ oppPos opp.val k := by
        by_contra hc
        push Not at hc
        have := (missB_iff _ _ _).2 hc
        rw [hmb] at this
        exact Bool.false_ne_true this
      have hkn : k < parts.val.length := by omega
      obtain ⟨e, gs, he, hgs, hr⟩ := hfr j hj1 (by omega) k (by omega) hkq
      obtain ⟨e0, op, len, he0, -, -, gs0', -, he01, -, -, -, -⟩ := hk k hkn
      obtain ⟨e0', e', he0', he', he1, -⟩ := hkeep k (by omega)
      rw [he0] at he0'
      obtain rfl := Option.some.inj he0'
      rw [he] at he'
      obtain rfl := Option.some.inj he'
      have hq : toPos label ++ [j] ∈ goalPositions parts.val[k].val :=
        oblPos_sub _ _ (by rw [← hoppk k hkn]; exact hkq)
      have hpre : toPos e.1 <+: toPos label ++ [j] := by
        rw [he1, he01]
        exact (gcp_spec hq).1 _ hq
      have hgl : (gl.val[k]?.map (·.val)).getD 0 = (toPos e.1).length := by
        rw [hglv k hkn, he1, he01]
      refine Or.inr ⟨e, List.mem_iff_getElem?.2 ⟨k, he⟩, gs, hgs, fun r hrr => ?_⟩
      obtain ⟨g, hg, h1, h2, h3⟩ := hr r hrr
      refine ⟨g, hg, h1, ?_, h3⟩
      rw [h2, hgl]
      exact List.prefix_iff_eq_append.1 hpre
  have hDG : DestGood nmg.val rules.val (toPos label) arity.val dests.val := by
    obtain ⟨-, -, -, hdrop, hkeep, -, htr⟩ := hF'
    intro d hd gs hgs
    obtain ⟨k, hkd, rfl⟩ := List.getElem_of_mem hd
    by_cases hkn : k < d0.val.length
    · have hkn' : k < parts.val.length := by scalar_tac
      obtain ⟨e0, e, he0, he, he1, gs0', gs', he0g, heg, habs_gs, -⟩ := hkeep k hkn
      rw [List.getElem?_eq_getElem hkd] at he
      obtain rfl := Option.some.inj he
      rw [hgs] at heg; cases heg
      obtain ⟨e0', op, len, he0', -, -, gs0, he02, he01, -, habs0, -, -, htr0, -⟩ := hk k hkn'
      rw [he0] at he0'; obtain rfl := Option.some.inj he0'
      rw [he02] at he0g; cases he0g
      refine ⟨?_, ?_⟩
      · obtain ⟨G, hG, hGp⟩ := Finset.mem_image.1 (gcpOf_mem_posMA_of_annCmp (hclass k hkn'))
        have hshort_mem : shortG (toPos e0.1) G ∈ absGoals gs.val := by
          rw [habs_gs, habs0, shortenState_eq]
          exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨G, hG, rfl⟩)
        obtain ⟨g_root, hg_root, hge⟩ := (mem_absGoals _ _).1 hshort_mem
        refine ⟨g_root, hg_root, ?_⟩
        have hpos_r : toPos g_root.announcement.position = shorten (toPos e0.1) G.announcement.pos :=
          congrArg (fun x : Goal F => x.announcement.pos) hge
        rw [hpos_r, hGp, ← hgcpP k hkn', ← he01, shorten, List.drop_length]
      · intro g hg
        rcases htr k hkn e0 dests.val[k] gs0' gs he0 (List.getElem?_eq_getElem hkd) he02 hgs g hg with
          h | ⟨h1, j, hj1, hj, hq, h2, h3⟩
        · obtain ⟨g1, hg1, hr1, hp1, hobl1⟩ := htr0 g h
          obtain ⟨g2, hg2, hc⟩ := hcl _ (List.getElem_mem hkn') g1 hg1
          refine Or.inr ⟨g2, hg2, hr1.trans hc.2.2.2, ?_, ?_, ?_⟩
          · rw [he1, hp1]; exact congrArg At.pos hc.2.1
          · rw [he1, hobl1]
            exact forall₂_map hc.1 (fun x y hxy => by
              simp [hxy.2.2, toPos_eq, hxy.2.1])
          · intro mo hmo
            obtain ⟨mo1, hmo1, hxy⟩ := forall₂_left hc.1 hmo
            have hq_mem : toPos mo1.position ∈ goalPositions parts.val[k].val :=
              oblPos_sub _ _ (by
                simp only [oblPos, List.mem_flatMap, List.mem_map]
                exact ⟨g1, hg1, mo1, hmo1, rfl⟩)
            have hpre : toPos dests.val[k].1 <+: toPos mo1.position := by
              rw [he1, he01]; exact (gcp_spec hq_mem).1 _ hq_mem
            simpa [toPos_eq, hxy.2.1] using hpre
        · have hq' : toPos label ++ [j] ∈ goalPositions parts.val[k].val :=
            oblPos_sub _ _ (by rw [← hoppk k hkn']; exact hq)
          have hpre : toPos dests.val[k].1 <+: toPos label ++ [j] := by
            rw [he1, he01]; exact (gcp_spec hq').1 _ hq'
          have hgl : (gl.val[k]?.map (·.val)).getD 0 = (toPos dests.val[k].1).length := by
            rw [hglv k hkn', he1, he01]
          refine Or.inl ⟨h1, j, hj1, by scalar_tac, ?_, h3⟩
          rw [h2, hgl]
          exact List.prefix_iff_eq_append.1 hpre
    · have hmem : dests.val[k] ∈ dests.val.drop d0.val.length := by
        rw [List.mem_iff_getElem]
        exact ⟨k - d0.val.length, by simp only [List.length_drop]; scalar_tac,
          by rw [List.getElem_drop]; fcongr 1; scalar_tac⟩
      obtain ⟨j, -, -, h2⟩ := forall₂_left hdrop hmem
      rw [h2] at hgs
      cases hgs
  have hDC : DestComplete nmg.val dests.val := by
    obtain ⟨-, -, -, -, hkeep, -, -⟩ := hF'
    intro g0 hg0
    obtain ⟨g1, hg1, hcl1⟩ := forall₂_left hLQ (hLp.symm.subset hg0)
    obtain ⟨P, hPm, hg1P⟩ := List.mem_flatMap.1 hg1
    obtain ⟨k, hkn, rfl⟩ := List.getElem_of_mem hPm
    obtain ⟨e0, op, len, he0, -, -, gs0, he02, -, -, -, -, -, -, hcmp0⟩ := hk k hkn
    obtain ⟨e0', e, he0', he, he1, gs0', gs, he0g, heg, -, -, hpre0⟩ := hkeep k (by scalar_tac)
    rw [he0] at he0'; obtain rfl := Option.some.inj he0'
    rw [he02] at he0g; cases he0g
    obtain ⟨g, hg, hr1, hp1, hobl1⟩ := hcmp0 g1 hg1P
    refine ⟨e, List.mem_iff_getElem?.2 ⟨k, he⟩, gs, heg, g, hpre0.subset hg,
      hr1.trans hcl1.2.2.2, ?_, ?_⟩
    · rw [he1, hp1]; exact congrArg At.pos hcl1.2.1
    · rw [he1, hobl1]
      exact forall₂_map hcl1.1 (fun x y hxy => by simp [hxy.2.2, toPos_eq, hxy.2.1])
  have hGR : GoalRules nmg.val rules.val (toPos label) arity.val dests.val := fun d hd gs hgs g hg => by
    rcases (hDG d hd gs hgs).2 g hg with ⟨h1, j, hj1, hja, hp, -⟩ | ⟨g0, hg0, hr, hp, -⟩
    · exact Or.inl ⟨h1, j, hj1, hja, hp⟩
    · exact Or.inr ⟨g0, hg0, hr, hp⟩
  have hNodup : (dests.val.map (toPos ·.1)).Nodup := by
    obtain ⟨-, -, hlenD, hdrop, hkeep, -, -⟩ := hF'
    have htake_len : (dests.val.take parts.val.length).length = parts.val.length := by
      rw [List.length_take]; scalar_tac
    have htake_pos : ∀ k (hkl : k < parts.val.length),
        toPos ((dests.val.take parts.val.length)[k]'(by scalar_tac)).1 =
          gcpOf (absGoals parts.val[k].val) := by
      intro k hkl
      obtain ⟨e0, op, len, he0, -, -, gs0, -, he01, -, -, -, -, -, -⟩ := hk k hkl
      obtain ⟨e0', e, he0', he, he1, -⟩ := hkeep k (by scalar_tac)
      rw [he0] at he0'; obtain rfl := Option.some.inj he0'
      have hkd : k < dests.val.length := by scalar_tac
      rw [List.getElem?_eq_getElem hkd] at he; obtain rfl := Option.some.inj he
      rw [List.getElem_take, he1, he01, hgcpP k hkl]
    have htake_nd : ((dests.val.take parts.val.length).map (toPos ·.1)).Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro ⟨i, hi⟩ ⟨j, hj⟩ heq
      simp only [List.length_map, htake_len] at hi hj
      simp only [List.getElem_map] at heq
      have heq' : gcpOf (absGoals parts.val[i].val) = gcpOf (absGoals parts.val[j].val) := by
        rw [← htake_pos i hi, ← htake_pos j hj]; exact heq
      have hcl_eq : absGoals parts.val[i].val = absGoals parts.val[j].val := by
        by_contra hne_cl
        exact gcpOf_ne_of_ne_annCmp (hclass i hi) (hclass j hj) hne_cl heq'
      have hmap : (parts.val.map fun P => absGoals P.val)[i]'(by simpa using hi) =
          (parts.val.map fun P => absGoals P.val)[j]'(by simpa using hj) := by
        simpa using hcl_eq
      exact Fin.ext (hP.nodup.getElem_inj_iff.1 hmap)
    have hdrop_map : (dests.val.drop parts.val.length).map (toPos ·.1) =
        (missL opp.val (toPos label) (arity.val + 1)).map (fun j => toPos label ++ [j]) := by
      rw [← hd0]
      exact forall₂_map_eq hdrop (fun e j h => h.1)
    have hmiss_nd : (missL opp.val (toPos label) (arity.val + 1)).Nodup :=
      (List.nodup_range' (s := 1) (n := arity.val)).filter _
    have hdrop_nd : ((dests.val.drop parts.val.length).map (toPos ·.1)).Nodup := by
      rw [hdrop_map]
      exact hmiss_nd.map (fun a b h => by simpa using h)
    have hdisj : ∀ p ∈ (dests.val.take parts.val.length).map (toPos ·.1),
        p ∉ (dests.val.drop parts.val.length).map (toPos ·.1) := by
      intro p hp1 hp2
      rw [hdrop_map, List.mem_map] at hp2
      obtain ⟨j, hj, rfl⟩ := hp2
      rw [List.mem_map] at hp1
      obtain ⟨e, he, hp_eq⟩ := hp1
      obtain ⟨k, hk_lt, rfl⟩ := List.getElem_of_mem he
      have hkl : k < parts.val.length := by scalar_tac
      have hgcp_eq : gcpOf (absGoals parts.val[k].val) = toPos label ++ [j] := by
        rw [← htake_pos k hkl]; exact hp_eq
      obtain ⟨g, hg⟩ := List.exists_mem_of_ne_nil _ (hP.ne _ (List.getElem_mem hkl))
      obtain ⟨g0, hg0, hclone⟩ := hcl _ (List.getElem_mem hkl) g hg
      have hne_g : g.obligations.val ≠ [] := by
        intro h0
        have := hclone.1.length_eq
        rw [h0, List.length_nil] at this
        exact hne g0 hg0 (List.eq_nil_of_length_eq_zero this)
      obtain ⟨mo, hmo⟩ := List.exists_mem_of_ne_nil _ hne_g
      have hq_mem : toPos mo.position ∈ oppPos opp.val k := by
        rw [hoppk k hkl]
        simp only [oblPos, List.mem_flatMap, List.mem_map]
        exact ⟨g, hg, mo, hmo, rfl⟩
      have hq_pre : toPos label ++ [j] <+: toPos mo.position := by
        rw [← hgcp_eq, ← hgcpP k hkl]
        exact (gcp_spec (oblPos_sub _ _ (by rw [← hoppk k hkl]; exact hq_mem))).1 _
          (oblPos_sub _ _ (by rw [← hoppk k hkl]; exact hq_mem))
      have hq_eq : toPos mo.position = toPos label ++ [j] :=
        hcmp' k j (toPos mo.position) hq_mem (Or.inl hq_pre)
      have hmb : missB opp.val (toPos label) j = true := by
        simp only [missL, List.mem_filter] at hj
        exact hj.2
      exact (missB_iff _ _ _).1 hmb k (by scalar_tac) (hq_eq ▸ hq_mem)
    rw [← List.take_append_drop parts.val.length dests.val, List.map_append, List.nodup_append]
    exact ⟨htake_nd, hdrop_nd, fun a ha b hb heq => hdisj a ha (heq ▸ hb)⟩
  refine ⟨dests, ?_, ?_, hFR, hGR, hNodup, hDG, hDC⟩
  · unfold merc_sabre.set_automaton.automaton.State.build_set_automaton_destinations
    have hi : alloc.vec.IntoIteratorVec.into_iter parts =
        (ok parts : Result (alloc.vec.into_iter.IntoIter (alloc.vec.Vec MatchGoal))) := rfl
    simp only [hpart, hi, Std.bind_ok]
    -- `ok parts` is typed at `IntoIter`, which `Std.bind_ok` only matches up to unfolding
    erw [Std.bind_ok]
    simp only [hloop, Std.bind_ok, Std.uncurry_apply_pair, hadd]
  obtain ⟨-, -, -, hdrop, hkeep, -⟩ := hF'
  -- the destinations of the parts
  have hA : ∀ k (h : k < parts.val.length), ∃ e, dests.val[k]? = some e ∧
      absDest (patterns rules.val) e =
        ⟨shortenState (gcpOf (absGoals parts.val[k].val))
          (absGoals parts.val[k].val ∪
            freshAt ar (patterns rules.val) (toPos label) f (absGoals parts.val[k].val)),
          gcpOf (absGoals parts.val[k].val)⟩ := by
    intro k h
    obtain ⟨e0, op, len, he0, -, -, gs0', he02, he01, -, habs, -, -⟩ := hk k h
    obtain ⟨e0', e, he0', he, he1, gs0, gs, he0g, heg, habs', -⟩ := hkeep k (by omega)
    rw [he0] at he0'
    cases he0'
    rw [he02] at he0g
    cases he0g
    refine ⟨e, he, ?_⟩
    obtain ⟨p, g⟩ := e
    simp only at heg he1
    subst heg he1
    simp only [absDest, Config.mk.injEq]
    refine ⟨?_, by rw [he01, hgcpP k h]⟩
    have hsu : ∀ c (A B : State F), shortenState c (A ∪ B) = shortenState c A ∪ shortenState c B :=
      fun c A B => Finset.image_union _ _
    rw [habs', habs, he01, hgcpP k h, hsu, freshAt_short]
    unfold addedF
    rw [hoppk k h, hglv k h, hgcpP k h, har]
  -- the argument positions without an obligation
  have hmiss : ∀ j, j ∈ missL opp.val (toPos label) (arity.val + 1) ↔
      (j ∈ argPos ar f ∧ ∀ g ∈ absGoals nmg.val, toPos label ++ [j] ∉ pos g.obligations) := by
    intro j
    simp only [missL, missB, List.mem_filter, List.mem_range'_1, argPos, Finset.mem_image,
      Finset.mem_range, List.all_eq_true, List.mem_range, decide_eq_true_eq, Nat.add_sub_cancel]
    constructor
    · rintro ⟨⟨h1, h2⟩, hall⟩
      refine ⟨⟨j - 1, by omega, by omega⟩, fun G hG hq => ?_⟩
      obtain ⟨P, hPm, hGP⟩ := hXP G hG
      obtain ⟨k, hkn, rfl⟩ := List.getElem_of_mem hPm
      exact hall k (by omega) (by rw [hoppk k hkn]; exact (mem_oblPos_iff _ _).2 ⟨G, hGP, hq⟩)
    · rintro ⟨⟨a, ha, rfl⟩, hall⟩
      refine ⟨⟨by omega, by omega⟩, fun k hk' hq => ?_⟩
      have hkn : k < parts.val.length := by omega
      rw [hoppk k hkn] at hq
      obtain ⟨G, hG, hqG⟩ := (mem_oblPos_iff _ _).1 hq
      exact hall G (hPX _ (List.getElem_mem hkn) G hG) hqG
  -- assembly
  have hsplit : dests.val = dests.val.take parts.val.length ++ dests.val.drop parts.val.length :=
    (List.take_append_drop _ _).symm
  ext x
  simp only [List.mem_toFinset, mercDests, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
  rw [hsplit, List.map_append, List.mem_append]
  apply or_congr
  · constructor
    · intro hx
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
      obtain ⟨k, hkx⟩ := List.mem_iff_getElem?.1 he
      rw [List.getElem?_take] at hkx
      by_cases hkn : k < parts.val.length
      · simp only [hkn, ↓reduceIte] at hkx
        obtain ⟨e', he', hval⟩ := hA k hkn
        rw [he'] at hkx
        cases hkx
        exact ⟨_, hclass k hkn, hval.symm⟩
      · simp [hkn] at hkx
    · rintro ⟨K, hK, rfl⟩
      rw [← hP.classes] at hK
      simp only [List.mem_toFinset, List.mem_map] at hK
      obtain ⟨P, hPm, rfl⟩ := hK
      obtain ⟨k, hkn, rfl⟩ := List.getElem_of_mem hPm
      obtain ⟨e, he, hval⟩ := hA k hkn
      refine List.mem_map.2 ⟨e, ?_, hval⟩
      rw [List.mem_iff_getElem?]
      exact ⟨k, by rw [List.getElem?_take]; simp [hkn, he]⟩
  · constructor
    · intro hx
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
      rw [← hd0] at he
      obtain ⟨j, hj, hej1, hej2⟩ := forall₂_left hdrop he
      refine ⟨j, (hmiss j).1 hj, ?_⟩
      obtain ⟨p, g⟩ := e
      simp only at hej1 hej2
      subst hej2
      simp [absDest, hej1]
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨e, he, hej1, hej2⟩ := forall₂_right hdrop ((hmiss j).2 hj)
      rw [hd0] at he
      refine List.mem_map.2 ⟨e, he, ?_⟩
      obtain ⟨p, g⟩ := e
      simp only at hej1 hej2
      subst hej2
      simp [absDest, hej1]

theorem argList_length_le (p : Position) :
    ∀ (args : List (Pat F)) (k : ℕ), (argList p args k).length ≤ args.length
  | [], _ => by simp [argList]
  | a :: ts, k => by
    have := argList_length_le p ts (k + 1)
    by_cases ha : a = .omega <;> simp [argList, ha] <;> omega

theorem flat_self (f : F) (l : Position) :
    ∀ (A : List (At F)), (∀ b ∈ A, b.pos ≠ l) → A.flatMap (redObl f l) = A
  | [], _ => rfl
  | b :: A, h => by
    have hb : redObl f l b = [b] := by
      unfold redObl; rw [ite_eq_right (fun hh => h b List.mem_cons_self hh.1)]
    rw [List.flatMap_cons, hb, flat_self f l A (fun c hc => h c (List.mem_cons_of_mem _ hc))]
    rfl

/-- With distinct positions, reducing adds at most `ar f` obligations. -/
theorem flat_length_le (ar : F → ℕ) (f : F) (l : Position) :
    ∀ (A : List (At F)), (A.map At.pos).Nodup →
      (∀ a ∈ A, a.pos = l → ∃ args, a.pat = .app f args ∧ args.length = ar f) →
      (A.flatMap (redObl f l)).length ≤ A.length + ar f
  | [], _, _ => by simp
  | a :: A, hnd, hA => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    by_cases hal : a.pos = l
    · obtain ⟨args, h1, h2⟩ := hA a List.mem_cons_self hal
      have hr : redObl f l a = argList a.pos args 1 := by
        unfold redObl; rw [ite_eq_left ⟨hal, by rw [h1]; rfl⟩, h1]
      rw [hr, flat_self f l A (fun b hb e => hnd.1 ⟨b, hb, e.trans hal.symm⟩)]
      have := argList_length_le a.pos args 1
      omega
    · have hr : redObl f l a = [a] := by
        unfold redObl; rw [ite_eq_right (fun hh => hal hh.1)]
      rw [hr]
      have := flat_length_le ar f l A hnd.2 (fun b hb => hA b (List.mem_cons_of_mem _ hb))
      simp only [List.length_singleton]
      omega

theorem flat_length_goal (ar : F → ℕ) (f : F) (l : Position) (g : MatchGoal)
    (hg : GoalOK ar g) (hc : Cls f l g = .Reducible) :
    ((g.obligations.val.map (absObl)).flatMap (redObl f l)).length ≤
      g.obligations.val.length + ar f := by
  have hq := ((cls_reducible_iff ar f l g hg).1 hc).1
  have := flat_length_le ar f l _ (by rw [List.map_map]; exact hg.1) (atl_of_q ar f l g hg hq)
  simpa using this

theorem sum_forall₂_le {α β : Type} {Fb : β → ℕ} {Ga : α → ℕ} {l : List α} {l' : List β}
    (h : List.Forall₂ (fun a b => Fb b ≤ Ga a) l l') : (l'.map Fb).sum ≤ (l.map Ga).sum := by
  induction h with
  | nil => simp
  | cons hab _ ih => simp only [List.map_cons, List.sum_cons]; omega

theorem sum_filters_le (f : F) (l : Position) (w wU wR : MatchGoal → ℕ) :
    ∀ (pre : List MatchGoal), (∀ g ∈ pre, Cls f l g = .Unchanged → wU g ≤ w g) →
      (∀ g ∈ pre, Cls f l g = .Reducible → wR g ≤ w g) →
      ((pre.filter fun g => decide (Cls f l g = .Unchanged)).map wU).sum +
        ((pre.filter fun g => decide (Cls f l g = .Reducible)).map wR).sum ≤ (pre.map w).sum
  | [], _, _ => by simp
  | g :: pre, hU, hR => by
    have ih := sum_filters_le f l w wU wR pre (fun x hx => hU x (List.mem_cons_of_mem _ hx))
      (fun x hx => hR x (List.mem_cons_of_mem _ hx))
    have hU' := hU g List.mem_cons_self
    have hR' := hR g List.mem_cons_self
    cases hc : Cls f l g <;> simp [hc] at hU' hR' ⊢ <;> omega

theorem sum_add_length {α : Type} (Fa : α → ℕ) :
    ∀ (l : List α), (l.map Fa).sum + l.length = (l.map fun x => Fa x + 1).sum
  | [] => by simp
  | a :: l => by
    have := sum_add_length Fa l
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem sum_red_le (ar : F → ℕ) (f : F) (l : Position) (arity : Std.Usize)
    (har : arity.val = ar f) :
    ∀ (L L' : List MatchGoal), List.Forall₂ (fun g g' : MatchGoal => g'.obligations.val.length =
        ((g.obligations.val.map (absObl)).flatMap (redObl f l)).length) L L' →
      (∀ g ∈ L, GoalOK ar g ∧ Cls f l g = .Reducible) →
      (L'.map fun g => g.obligations.val.length + 1).sum ≤
        (L.map fun g => g.obligations.val.length + arity.val + 1).sum := by
  intro L L' h hmem
  induction h with
  | nil => simp
  | @cons a b L L' hab _ ih =>
    have := flat_length_goal ar f l a (hmem a List.mem_cons_self).1 (hmem a List.mem_cons_self).2
    have ih' := ih (fun g hg => hmem g (List.mem_cons_of_mem _ hg))
    simp only [List.map_cons, List.sum_cons]
    omega

/-- The size of the new goals, from `TransitionSmall`. -/
theorem new_goals_size (ar : F → ℕ) (s : SAState) (symbol : DataFunctionSymbol)
    (arity : Std.Usize) (rules : Slice Rule) (har : arity.val = ar (symbol))
    (hinv : StepInv ar s) (hts : TransitionSmall s arity rules)
    (y2 y3 : alloc.vec.Vec MatchGoal)
    (hdc : DCount (symbol) (toPos s.label) s.match_goals.val y2.val y3.val)
    (nmg : alloc.vec.Vec MatchGoal) (hn : List.Forall₂ (GoalClone) (y2.val ++ y3.val) nmg.val) :
    (nmg.val.map fun g => g.obligations.val.length).sum + nmg.val.length +
      arity.val * (rules.val.length + 1) + 1 < Std.Usize.max := by
  have hgood : ∀ g ∈ s.match_goals.val, GoalOK ar g := fun g hg =>
    ⟨(hinv.distinct g hg).1, (hinv.distinct g hg).2, (hinv.obl hg)⟩
  have e1 : (nmg.val.map fun g => g.obligations.val.length + 1).sum ≤
      ((y2.val ++ y3.val).map fun g => g.obligations.val.length + 1).sum :=
    sum_forall₂_le (hn.imp fun a b h => by rw [← h.1.length_eq])
  have e2 : (y2.val.map fun g => g.obligations.val.length + 1).sum ≤
      ((s.match_goals.val.filter fun g => decide (Cls (symbol) (toPos s.label) g =
        .Unchanged)).map fun g => g.obligations.val.length + 1).sum :=
    sum_forall₂_le (hdc.1.imp fun a b h => by rw [h])
  have e3 : (y3.val.map fun g => g.obligations.val.length + 1).sum ≤
      ((s.match_goals.val.filter fun g => decide (Cls (symbol) (toPos s.label) g =
        .Reducible)).map fun g => g.obligations.val.length + arity.val + 1).sum := by
    refine sum_red_le ar (symbol) (toPos s.label) arity har _ _ hdc.2 (fun g hg => ?_)
    have hg' : g ∈ s.match_goals.val ∧
        Cls (symbol) (toPos s.label) g = .Reducible := by simpa using hg
    exact ⟨hgood g hg'.1, hg'.2⟩
  have e4 : ((s.match_goals.val.filter fun g => decide (Cls (symbol) (toPos s.label) g =
        .Unchanged)).map fun g => g.obligations.val.length + 1).sum +
      ((s.match_goals.val.filter fun g => decide (Cls (symbol) (toPos s.label) g =
        .Reducible)).map fun g => g.obligations.val.length + arity.val + 1).sum ≤
      (s.match_goals.val.map fun g => g.obligations.val.length + arity.val + 1).sum :=
    sum_filters_le (symbol) (toPos s.label)
    (fun g => g.obligations.val.length + arity.val + 1)
    (fun g => g.obligations.val.length + 1) (fun g => g.obligations.val.length + arity.val + 1)
    s.match_goals.val (fun _ _ _ => by omega) (fun _ _ _ => le_refl _)
  have e5 := sum_add_length (fun g : MatchGoal => g.obligations.val.length) nmg.val
  rw [List.map_append, List.sum_append] at e1
  have hts' : (s.match_goals.val.map fun g => g.obligations.val.length + arity.val + 1).sum +
      arity.val * (rules.val.length + 1) + 1 < Std.Usize.max := hts
  omega

theorem drel_len_sum {f : F} {l : Position} :
    ∀ {pre : List MatchGoal} {c u r : List MatchGoal}, DRel f l pre c u r →
      u.length + r.length ≤ pre.length := by
  intro pre c u r h
  obtain ⟨-, hu, hr⟩ := h
  have e2 := congrArg List.length hu
  have e3 := congrArg List.length hr
  simp only [List.length_map] at e2 e3
  rw [e2, e3]
  clear e2 e3 hu hr
  induction pre with
  | nil => simp
  | cons g pre ih =>
    simp only [List.filter_cons, List.length_cons]
    cases Cls f l g <;> simp <;> omega

/-- **One transition.** -/
theorem derive_transition_spec (ar : DataFunctionSymbol → ℕ) : DeriveTransitionSpec ar := by
  intro s symbol arity rules hinv hs hts har hrules hwfr
  obtain ⟨⟨y1, y2, y3⟩, hy, hd, hdc, -⟩ := deriv_loop_ok ar s symbol arity har hinv hs
  have hcd : merc_sabre.set_automaton.automaton.State.compute_derivative s symbol arity =
      ok ⟨y1, y2, y3⟩ := by
    unfold merc_sabre.set_automaton.automaton.State.compute_derivative
    rw [hy]
    simp only [Std.bind_ok, Std.uncurry_apply_pair]
  have hgood : ∀ g ∈ s.match_goals.val, GoalOK ar g := fun g hg =>
    ⟨(hinv.distinct g hg).1, (hinv.distinct g hg).2, (hinv.obl hg)⟩
  obtain ⟨hder, heta⟩ := drel_deriv ar _ _ _ _ _ _ hgood hd
  obtain ⟨o, ho, hoabs, -⟩ := outputs_loop_ok ⟨y1, y2, y3⟩
  have hlen : y2.val.length + y3.val.length ≤ Std.Usize.max := by
    have := drel_len_sum hd
    have := s.match_goals.property
    scalar_tac
  obtain ⟨nmg, hn, hnc⟩ := newgoals_loop_ok y3 y2 hlen
  have hnabs : nmg.val.map (absGoal) = (y2.val ++ y3.val).map (absGoal) :=
    forall₂_map hnc (fun x y h => absGoal_of_goalClone h)
  have hX : absGoals nmg.val =
      deriv ar ∅ (absGoals s.match_goals.val) (toPos s.label) (symbol) := by
    rw [← hder, absGoals, hnabs, absGoals]
  have hne_nmg : ∀ g ∈ nmg.val, g.obligations.val ≠ [] := by
    intro g hg h0
    have hG : absGoal g ∈ deriv ar ∅ (absGoals s.match_goals.val) (toPos s.label) symbol := by
      rw [← hX]; exact (mem_absGoals _ _).2 ⟨g, hg, rfl⟩
    simp only [deriv, Finset.biUnion_empty, Finset.union_empty, Finset.mem_union,
      Finset.mem_filter] at hG
    rcases hG with ⟨hGs, -⟩ | ⟨-, hneG⟩
    · obtain ⟨g0, hg0, hge⟩ := (mem_absGoals _ _).1 hGs
      have h1 : (absGoal g0).1 = ∅ := by rw [hge]; simp [absGoal, h0]
      obtain ⟨mo, hmo⟩ := List.exists_mem_of_ne_nil _ (hinv.distinct g0 hg0).2
      have h2 : absObl mo ∈ (absGoal g0).1 := (mem_absGoal_obl _ _).2 ⟨mo, hmo, rfl⟩
      rw [h1] at h2; exact Finset.notMem_empty _ h2
    · exact hneG (by simp [absGoal, h0])
  have hS := shyp_of_stepInv ar s hinv
  have hshort := short_of_deriv ar (symbol) Std.Usize.max (fun G hG => by
      obtain ⟨g, hg, rfl⟩ := (mem_absGoals _ _).1 hG
      have hgb := hinv.bounded.2 g hg
      refine ⟨(bounded_iff _).1 hgb.1, fun a ha => ?_⟩
      obtain ⟨mo, hmo, rfl⟩ := (mem_absGoal_obl _ _).1 ha
      exact (bounded_iff _).1 (hgb.2 mo hmo)) hs.1
  have hb : ∀ g ∈ nmg.val, GoalBounded g := by
    intro g hg
    have hG : absGoal g ∈ deriv ar ∅ (absGoals s.match_goals.val) (toPos s.label)
        (symbol) := by
      rw [← hX]; exact (mem_absGoals _ _).2 ⟨g, hg, rfl⟩
    obtain ⟨h1, h2⟩ := hshort _ hG
    refine ⟨(bounded_iff _).2 h1, fun mo hmo => (bounded_iff _).2 ?_⟩
    exact h2 (absObl mo) ((mem_absGoal_obl _ _).2 ⟨mo, hmo, rfl⟩)
  obtain ⟨dests, hbd, hbabs, -, -, hnd, -, -⟩ := build_destinations_ok ar (symbol) s.label arity rules
    nmg har (hX ▸ xhyp_of_shyp ar _ _ hS) (hX ▸ cmpHyp_of_shyp ar _ hS) hne_nmg hb hs.1
    (new_goals_size ar s symbol arity rules har hinv hts y2 y3 hdc nmg hnc)
  obtain ⟨s1, hs1, hperm⟩ := sort_dests_ok dests.slice
  have hLs : (patterns rules.val).Nonempty := by
    obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil _ hrules
    exact ⟨toPat r.lhs, by simp only [patterns, List.mem_toFinset, List.mem_map]; exact ⟨r, hr, rfl⟩⟩
  refine ⟨o, ⟨s1⟩, ?_, ?_, ?_, ?_⟩
  · unfold merc_sabre.set_automaton.automaton.State.derive_transition
    simp only [hcd, ho, hn, hbd, Std.bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true,
      ite_false, Std.lift, alloc.vec.Vec.deref_mut, hs1]
  · rw [hoabs, ← heta]
    ext x
    simp [absGoals, absGoal]
  · rw [deltaBy_eq_mercDests ar _ _ _ _ (xhyp_of_shyp ar _ _ hS) hLs, ← hX, ← hbabs]
    exact List.toFinset_eq_of_perm _ _ (hperm.map _)
  · exact (hperm.map (toPos ·.1)).nodup_iff.2 hnd

private theorem absGoal_obligations_drop {p : Position} {g0 g : MatchGoal}
    (h : g.obligations.val.map (fun mo => (mo.pattern, toPos mo.position)) =
      g0.obligations.val.map (fun mo => (mo.pattern, (toPos mo.position).drop p.length))) :
    (absGoal g).obligations =
      (absGoal g0).obligations.image (fun a => ⟨a.pat, shorten p a.pos⟩) := by
  have e : g.obligations.val.map absObl =
      (g0.obligations.val.map absObl).map (fun a => ⟨a.pat, shorten p a.pos⟩) := by
    calc g.obligations.val.map absObl
        = (g.obligations.val.map fun mo => (mo.pattern, toPos mo.position)).map
            (fun x => ⟨toPat x.1, x.2⟩) := by rw [List.map_map]; rfl
      _ = (g0.obligations.val.map fun mo => (mo.pattern, (toPos mo.position).drop p.length)).map
            (fun x => ⟨toPat x.1, x.2⟩) := by rw [h]
      _ = (g0.obligations.val.map absObl).map (fun a => ⟨a.pat, shorten p a.pos⟩) := by
            simp [List.map_map, Function.comp_def, absObl, shorten]
  simp only [absGoal, e, ← toFinset_map']

private theorem redGoal_obligations_eq {ar : F → ℕ} {f : F} {l : Position} {g : MatchGoal}
    (hgood : GoalOK ar g) (hred : Cls f l g = .Reducible) :
    (∃ a ∈ (absGoal g).obligations, a.pos = l ∧ a.pat.hd = some f) ∧
    reduce ar (absGoal g).obligations f l ≠ ∅ ∧
    (redGoal f l g).obligations = reduce ar (absGoal g).obligations f l := by
  obtain ⟨hq, hne⟩ := (cls_reducible_iff ar f l g hgood).1 hred
  have hq' : ∃ a ∈ (absGoal g).obligations, a.pos = l ∧ a.pat.hd = some f := by
    rwa [← q_absGoal] at hq
  have hred_eq : (redGoal f l g).obligations = reduce ar (absGoal g).obligations f l := by
    simp only [redGoal]
    rw [redObl_toFinset ar f l _ (atl_of_q ar f l g hgood hq)]
    rfl
  refine ⟨hq', ?_, hred_eq⟩
  rw [← hred_eq]
  simpa [redGoal, List.toFinset_eq_empty_iff] using hne

/-- **The announced rules** (`DeriveTransitionRulesSpec`): the steps of `derive_transition_spec`,
keeping the rules of the completed goals (`DRelR`, `outputs_loop_ok`), the exact soundness and
completeness of surviving goals (`DRelG`, `DestGood`, `DestComplete`), and the exact fresh goals
(`FreshRules`). -/
theorem derive_transition_rules_spec (ar : DataFunctionSymbol → ℕ) : DeriveTransitionRulesSpec ar := by
  intro s symbol arity rules hinv hs hts har hrules hwfr
  obtain ⟨⟨y1, y2, y3⟩, hy, hd, hdc, hdr, -, -, -, -, hdg⟩ := deriv_loop_ok ar s symbol arity har hinv hs
  have hcd : merc_sabre.set_automaton.automaton.State.compute_derivative s symbol arity =
      ok ⟨y1, y2, y3⟩ := by
    unfold merc_sabre.set_automaton.automaton.State.compute_derivative
    rw [hy]
    simp only [Std.bind_ok, Std.uncurry_apply_pair]
  have hgood : ∀ g ∈ s.match_goals.val, GoalOK ar g := fun g hg =>
    ⟨(hinv.distinct g hg).1, (hinv.distinct g hg).2, (hinv.obl hg)⟩
  obtain ⟨hder, heta⟩ := drel_deriv ar _ _ _ _ _ _ hgood hd
  obtain ⟨o, ho, -, hor⟩ := outputs_loop_ok ⟨y1, y2, y3⟩
  have hlen : y2.val.length + y3.val.length ≤ Std.Usize.max := by
    have := drel_len_sum hd
    have := s.match_goals.property
    scalar_tac
  obtain ⟨nmg, hn, hnc⟩ := newgoals_loop_ok y3 y2 hlen
  have hnabs : nmg.val.map (absGoal) = (y2.val ++ y3.val).map (absGoal) :=
    forall₂_map hnc (fun x y h => absGoal_of_goalClone h)
  have hX : absGoals nmg.val =
      deriv ar ∅ (absGoals s.match_goals.val) (toPos s.label) (symbol) := by
    rw [← hder, absGoals, hnabs, absGoals]
  have hne_nmg : ∀ g ∈ nmg.val, g.obligations.val ≠ [] := by
    intro g hg h0
    have hG : absGoal g ∈ deriv ar ∅ (absGoals s.match_goals.val) (toPos s.label) symbol := by
      rw [← hX]; exact (mem_absGoals _ _).2 ⟨g, hg, rfl⟩
    simp only [deriv, Finset.biUnion_empty, Finset.union_empty, Finset.mem_union,
      Finset.mem_filter] at hG
    rcases hG with ⟨hGs, -⟩ | ⟨-, hneG⟩
    · obtain ⟨g0, hg0, hge⟩ := (mem_absGoals _ _).1 hGs
      have h1 : (absGoal g0).1 = ∅ := by rw [hge]; simp [absGoal, h0]
      obtain ⟨mo, hmo⟩ := List.exists_mem_of_ne_nil _ (hinv.distinct g0 hg0).2
      have h2 : absObl mo ∈ (absGoal g0).1 := (mem_absGoal_obl _ _).2 ⟨mo, hmo, rfl⟩
      rw [h1] at h2; exact Finset.notMem_empty _ h2
    · exact hneG (by simp [absGoal, h0])
  have hS := shyp_of_stepInv ar s hinv
  have hshort := short_of_deriv ar (symbol) Std.Usize.max (fun G hG => by
      obtain ⟨g, hg, rfl⟩ := (mem_absGoals _ _).1 hG
      have hgb := hinv.bounded.2 g hg
      refine ⟨(bounded_iff _).1 hgb.1, fun a ha => ?_⟩
      obtain ⟨mo, hmo, rfl⟩ := (mem_absGoal_obl _ _).1 ha
      exact (bounded_iff _).1 (hgb.2 mo hmo)) hs.1
  have hb : ∀ g ∈ nmg.val, GoalBounded g := by
    intro g hg
    have hG : absGoal g ∈ deriv ar ∅ (absGoals s.match_goals.val) (toPos s.label)
        (symbol) := by
      rw [← hX]; exact (mem_absGoals _ _).2 ⟨g, hg, rfl⟩
    obtain ⟨h1, h2⟩ := hshort _ hG
    refine ⟨(bounded_iff _).2 h1, fun mo hmo => (bounded_iff _).2 ?_⟩
    exact h2 (absObl mo) ((mem_absGoal_obl _ _).2 ⟨mo, hmo, rfl⟩)
  obtain ⟨dests, hbd, -, hfr, -, -, hdg_dest, hdc_dest⟩ := build_destinations_ok ar (symbol) s.label
    arity rules nmg har (hX ▸ xhyp_of_shyp ar _ _ hS) (hX ▸ cmpHyp_of_shyp ar _ hS) hne_nmg hb hs.1
    (new_goals_size ar s symbol arity rules har hinv hts y2 y3 hdc nmg hnc)
  obtain ⟨s1, hs1, hperm⟩ := sort_dests_ok dests.slice
  refine ⟨o, ⟨s1⟩, ?_, ?_, ?_, ?_, ?_⟩
  · unfold merc_sabre.set_automaton.automaton.State.derive_transition
    simp only [hcd, ho, hn, hbd, Std.bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true,
      ite_false, Std.lift, alloc.vec.Vec.deref_mut, hs1]
  · have e1 : o.val.map (fun a => (a.rule, toPos a.position)) = y1.val.map ruleAnn := hor
    unfold DRelR at hdr
    rw [e1, hdr]
    have hf : s.match_goals.val.filter
          (fun g => decide (Cls symbol (toPos s.label) g = .Completed)) =
        s.match_goals.val.filter
          (fun g => decide ((absGoal g).obligations = {⟨shallow ar symbol, toPos s.label⟩})) :=
      List.filter_congr fun g hg =>
        decide_eq_decide.2 (cls_completed_iff ar symbol (toPos s.label) g (hgood g hg))
    rw [hf]
    rfl
  · intro d hd gs hgs g hg
    rcases (destGood_perm hperm.symm hdg_dest d hd gs hgs).2 g hg with
      ⟨h1, j, hj1, hja, hp, hobl⟩ | ⟨g0, hg0, hr, hp, hobl, -⟩
    · exact Or.inl ⟨h1, j, hj1, hja, hp, hobl⟩
    · obtain ⟨g1, hg1, hc⟩ := forall₂_right hnc hg0
      have hg_obl := absGoal_obligations_drop hobl
      rw [absGoal_of_goalClone hc] at hg_obl
      have hpos01 : toPos g0.announcement.position = toPos g1.announcement.position :=
        congrArg At.pos hc.2.1
      rcases List.mem_append.1 hg1 with hg1u | hg1r
      · have hm : ruleGoal g1 ∈ y2.val.map ruleGoal := List.mem_map_of_mem hg1u
        rw [hdg.1, List.mem_map] at hm
        obtain ⟨g2, hg2f, he⟩ := hm
        rw [List.mem_filter, decide_eq_true_eq] at hg2f
        obtain ⟨hg2, hcls⟩ := hg2f
        simp only [ruleGoal, Prod.mk.injEq] at he
        refine Or.inr ⟨g2, hg2, hr.trans (hc.2.2.2.trans he.1.symm), ?_, Or.inl ⟨?_, ?_⟩⟩
        · rw [hp, hpos01]; exact congrArg (fun x : Goal F => x.announcement.pos) he.2.symm
        · exact (cls_unchanged_iff symbol (toPos s.label) g2).1 hcls
        · rw [hg_obl, ← he.2]
      · have hm : ruleGoal g1 ∈ y3.val.map ruleGoal := List.mem_map_of_mem hg1r
        rw [hdg.2, List.mem_map] at hm
        obtain ⟨g2, hg2f, he⟩ := hm
        rw [List.mem_filter, decide_eq_true_eq] at hg2f
        obtain ⟨hg2, hcls⟩ := hg2f
        simp only [ruleGoal, redRuleGoal, Prod.mk.injEq] at he
        obtain ⟨hq', hne_r, hred_eq⟩ := redGoal_obligations_eq (hgood g2 hg2) hcls
        refine Or.inr ⟨g2, hg2, hr.trans (hc.2.2.2.trans he.1.symm), ?_, Or.inr ⟨hq', hne_r, ?_⟩⟩
        · rw [hp, hpos01]
          exact congrArg (fun x : Goal F => x.announcement.pos) he.2.symm
        · rw [hg_obl, ← he.2, hred_eq]
  · intro g2 hg2 hsurv
    rcases hsurv with hunch | ⟨hq', hne_r⟩
    · have hcls : Cls symbol (toPos s.label) g2 = .Unchanged :=
        (cls_unchanged_iff symbol (toPos s.label) g2).2 hunch
      have hm : ruleGoal g2 ∈ (s.match_goals.val.filter fun g =>
          decide (Cls symbol (toPos s.label) g = .Unchanged)).map ruleGoal :=
        List.mem_map_of_mem (List.mem_filter.2 ⟨hg2, decide_eq_true hcls⟩)
      rw [← hdg.1, List.mem_map] at hm
      obtain ⟨g1, hg1, he⟩ := hm
      obtain ⟨g0, hg0, hc⟩ := forall₂_left hnc (List.mem_append_left _ hg1)
      obtain ⟨d, hd, gs, hgs, g, hg, hr, hp, hobl⟩ :=
        destComplete_perm hperm.symm hdc_dest g0 hg0
      simp only [ruleGoal, Prod.mk.injEq] at he
      have hpos01 : toPos g0.announcement.position = toPos g1.announcement.position :=
        congrArg At.pos hc.2.1
      refine ⟨d, hd, gs, hgs, g, hg, hr.trans (hc.2.2.2.trans he.1), ?_, Or.inl ⟨hunch, ?_⟩⟩
      · rw [hp, hpos01]
        exact congrArg (fun x : Goal F => x.announcement.pos) he.2
      · rw [absGoal_obligations_drop hobl, absGoal_of_goalClone hc, he.2]
    · have hq : ∃ mo ∈ g2.obligations.val, toPos mo.position = toPos s.label ∧
          (toPat mo.pattern).hd = some symbol := by
        rwa [← q_absGoal]
      have hne_l : (g2.obligations.val.map absObl).flatMap (redObl symbol (toPos s.label)) ≠ [] := by
        intro h0
        apply hne_r
        rw [show (absGoal g2).obligations = (g2.obligations.val.map absObl).toFinset from rfl,
          ← redObl_toFinset ar symbol (toPos s.label) _ (atl_of_q ar symbol (toPos s.label) g2 (hgood g2 hg2) hq)]
        simp [h0]
      have hcls : Cls symbol (toPos s.label) g2 = .Reducible :=
        (cls_reducible_iff ar symbol (toPos s.label) g2 (hgood g2 hg2)).2 ⟨hq, hne_l⟩
      have hm : redRuleGoal symbol (toPos s.label) g2 ∈ (s.match_goals.val.filter fun g =>
          decide (Cls symbol (toPos s.label) g = .Reducible)).map (redRuleGoal symbol (toPos s.label)) :=
        List.mem_map_of_mem (List.mem_filter.2 ⟨hg2, decide_eq_true hcls⟩)
      rw [← hdg.2, List.mem_map] at hm
      obtain ⟨g1, hg1, he⟩ := hm
      obtain ⟨g0, hg0, hc⟩ := forall₂_left hnc (List.mem_append_right _ hg1)
      obtain ⟨d, hd, gs, hgs, g, hg, hr, hp, hobl⟩ :=
        destComplete_perm hperm.symm hdc_dest g0 hg0
      simp only [ruleGoal, redRuleGoal, Prod.mk.injEq] at he
      obtain ⟨-, -, hred_eq⟩ := redGoal_obligations_eq (hgood g2 hg2) hcls
      have hpos01 : toPos g0.announcement.position = toPos g1.announcement.position :=
        congrArg At.pos hc.2.1
      refine ⟨d, hd, gs, hgs, g, hg, hr.trans (hc.2.2.2.trans he.1), ?_, Or.inr ⟨hq', hne_r, ?_⟩⟩
      · rw [hp, hpos01]
        exact congrArg (fun x : Goal F => x.announcement.pos) he.2
      · rw [absGoal_obligations_drop hobl, absGoal_of_goalClone hc, he.2, hred_eq]
  · exact freshRules_perm hperm.symm hfr

/-! ### `State::new` and invariant preservation (`DeriveTransitionPreservesInvSpec`) -/

private theorem state_new_inner_ok (goals : alloc.vec.Vec MatchGoal)
    (label : Option DataPosition) (i : Std.Usize) (hi : i.val < goals.val.length)
    (hroot_i : toPos goals.val[i.val].announcement.position = [])
    (hne_i : goals.val[i.val].obligations.val ≠ [])
    (hlab : ∀ l, label = some l → ∃ g ∈ goals.val, toPos g.announcement.position = [] ∧
      ∃ mo ∈ g.obligations.val, toPos mo.position = toPos l) :
    ∃ label1, merc_sabre.set_automaton.automaton.State.new_loop0_loop0 goals label i 0#usize =
        ok label1 ∧
      label1.isSome ∧
      ∀ l, label1 = some l → ∃ g ∈ goals.val, toPos g.announcement.position = [] ∧
        ∃ mo ∈ g.obligations.val, toPos mo.position = toPos l := by
  apply exists_ok_of_spec
  unfold merc_sabre.set_automaton.automaton.State.new_loop0_loop0
  have hfun : (fun (x : Option DataPosition × Std.Usize) =>
      match x with
      | (label1, j1) =>
        merc_sabre.set_automaton.automaton.State.new_loop0_loop0.body goals i label1 j1) =
      fun p => merc_sabre.set_automaton.automaton.State.new_loop0_loop0.body goals i p.1 p.2 := by
    funext ⟨a, b⟩; rfl
  rw [hfun]
  apply loop.spec_decr_nat
    (fun p : Option DataPosition × Std.Usize => goals.val[i.val].obligations.val.length - p.2.val)
    (fun p => p.2.val ≤ goals.val[i.val].obligations.val.length ∧
      (0 < p.2.val → p.1.isSome) ∧
      ∀ l, p.1 = some l → ∃ g ∈ goals.val, toPos g.announcement.position = [] ∧
        ∃ mo ∈ g.obligations.val, toPos mo.position = toPos l)
  · rintro ⟨lab, j⟩ ⟨hjle, hjsome, hjlab⟩
    dsimp only at hjle hjsome hjlab
    unfold merc_sabre.set_automaton.automaton.State.new_loop0_loop0.body
    have hmax := goals.val[i.val].obligations.property
    simp only [vec_index_ok _ _ hi, Std.bind_ok]
    by_cases hj : j.val < goals.val[i.val].obligations.val.length
    · obtain ⟨j1, hj1, hj1v⟩ := usize_succ_ok j (by scalar_tac)
      have hmo_mem : goals.val[i.val].obligations.val[j.val] ∈ goals.val[i.val].obligations.val :=
        List.getElem_mem hj
      obtain ⟨dp, hdp, hdpv⟩ := pos_clone_ok goals.val[i.val].obligations.val[j.val].position
      simp only [(vec_len_lt _ _).2 hj, ite_true, vec_index_ok _ _ hj, Std.bind_ok]
      cases lab with
      | none =>
        simp only [ite_true, hdp, hj1, Std.bind_ok, WP.spec_ok]
        refine ⟨⟨by scalar_tac, fun _ => rfl, ?_⟩, by scalar_tac⟩
        intro l hl
        obtain rfl := Option.some.inj hl
        exact ⟨goals.val[i.val], List.getElem_mem hi, hroot_i,
          goals.val[i.val].obligations.val[j.val], hmo_mem, by simp [toPos_eq, hdpv]⟩
      | some l =>
        simp only [pos_cmp_ok, Std.bind_ok]
        cases compare (toPos goals.val[i.val].obligations.val[j.val].position) (toPos l) with
        | lt =>
          simp only [ite_true, hdp, hj1, Std.bind_ok, WP.spec_ok]
          refine ⟨⟨by scalar_tac, fun _ => rfl, ?_⟩, by scalar_tac⟩
          intro l' hl'
          obtain rfl := Option.some.inj hl'
          exact ⟨goals.val[i.val], List.getElem_mem hi, hroot_i,
            goals.val[i.val].obligations.val[j.val], hmo_mem, by simp [toPos_eq, hdpv]⟩
        | eq =>
          simp only [Bool.false_eq_true, ite_false, hj1, Std.bind_ok, WP.spec_ok]
          exact ⟨⟨by scalar_tac, fun _ => rfl, hjlab⟩, by scalar_tac⟩
        | gt =>
          simp only [Bool.false_eq_true, ite_false, hj1, Std.bind_ok, WP.spec_ok]
          exact ⟨⟨by scalar_tac, fun _ => rfl, hjlab⟩, by scalar_tac⟩
    · have hj' : ¬ j < alloc.vec.Vec.len goals.val[i.val].obligations :=
        fun h'' => hj ((vec_len_lt _ _).1 h'')
      simp only [hj', ite_false, WP.spec_ok]
      have hpos : 0 < j.val := by
        have := List.length_pos_iff.2 hne_i
        scalar_tac
      exact ⟨hjsome hpos, hjlab⟩
  · exact ⟨by simp, by simp, hlab⟩

private theorem state_new_ok (goals : alloc.vec.Vec MatchGoal)
    (hb : ∀ g ∈ goals.val, GoalBounded g)
    (hne : ∀ g ∈ goals.val, g.obligations.val ≠ [])
    (hroot : ∃ g ∈ goals.val, toPos g.announcement.position = []) :
    ∃ s', merc_sabre.set_automaton.automaton.State.new goals = ok s' ∧
      s'.match_goals = goals ∧
      ∃ g ∈ goals.val, toPos g.announcement.position = [] ∧
        ∃ mo ∈ g.obligations.val, toPos mo.position = toPos s'.label := by
  have hloop : ∃ label, merc_sabre.set_automaton.automaton.State.new_loop0 goals none 0#usize =
        ok label ∧
      label.isSome ∧
      ∀ l, label = some l → ∃ g ∈ goals.val, toPos g.announcement.position = [] ∧
        ∃ mo ∈ g.obligations.val, toPos mo.position = toPos l := by
    apply exists_ok_of_spec
    unfold merc_sabre.set_automaton.automaton.State.new_loop0
    have hfun : (fun (x : Option DataPosition × Std.Usize) =>
        match x with
        | (label1, i1) =>
          merc_sabre.set_automaton.automaton.State.new_loop0.body goals label1 i1) =
        fun p => merc_sabre.set_automaton.automaton.State.new_loop0.body goals p.1 p.2 := by
      funext ⟨a, b⟩; rfl
    rw [hfun]
    apply loop.spec_decr_nat
      (fun p : Option DataPosition × Std.Usize => goals.val.length - p.2.val)
      (fun p => p.2.val ≤ goals.val.length ∧
        ((∃ k < p.2.val, ∃ g, goals.val[k]? = some g ∧ toPos g.announcement.position = []) →
          p.1.isSome) ∧
        ∀ l, p.1 = some l → ∃ g ∈ goals.val, toPos g.announcement.position = [] ∧
          ∃ mo ∈ g.obligations.val, toPos mo.position = toPos l)
    · rintro ⟨lab, i⟩ ⟨hile, hisome, hilab⟩
      dsimp only at hile hisome hilab
      unfold merc_sabre.set_automaton.automaton.State.new_loop0.body
      have hmax := goals.property
      by_cases hi : i.val < goals.val.length
      · obtain ⟨i1, hi1, hi1v⟩ := usize_succ_ok i (by scalar_tac)
        have hmem : goals.val[i.val] ∈ goals.val := List.getElem_mem hi
        simp only [(vec_len_lt _ _).2 hi, ite_true, vec_index_ok _ _ hi,
          is_empty_ok _ (hb _ hmem).1, Std.bind_ok]
        by_cases hemp : toPos goals.val[i.val].announcement.position = []
        · obtain ⟨lab1, hlab1, hsome1, hinv1⟩ :=
            state_new_inner_ok goals lab i hi hemp (hne _ hmem) hilab
          simp only [decide_eq_true hemp, ite_true, hlab1, hi1, Std.bind_ok, WP.spec_ok]
          exact ⟨⟨by scalar_tac, fun _ => hsome1, hinv1⟩, by scalar_tac⟩
        · simp only [decide_eq_false hemp, Bool.false_eq_true, ite_false, hi1, Std.bind_ok, WP.spec_ok]
          refine ⟨⟨by scalar_tac, ?_, hilab⟩, by scalar_tac⟩
          rintro ⟨k, hk, g, hgk, hgp⟩
          have hkne : k ≠ i.val := by
            intro heq
            subst heq
            rw [List.getElem?_eq_getElem hi] at hgk
            obtain rfl := Option.some.inj hgk
            exact hemp hgp
          exact hisome ⟨k, by scalar_tac, g, hgk, hgp⟩
      · have hi' : ¬ i < alloc.vec.Vec.len goals := fun h'' => hi ((vec_len_lt _ _).1 h'')
        simp only [hi', ite_false, WP.spec_ok]
        obtain ⟨g, hg, hgp⟩ := hroot
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hg
        have hlt : k < i.val := by scalar_tac
        exact ⟨hisome ⟨k, hlt, goals.val[k], List.getElem?_eq_getElem hk, hgp⟩, hilab⟩
    · exact ⟨by simp, by rintro ⟨k, hk, -⟩; scalar_tac, by simp⟩
  obtain ⟨lab, hlab, hsome, hinv⟩ := hloop
  cases lab with
  | none => simp at hsome
  | some dp =>
    refine ⟨{ label := dp, match_goals := goals }, ?_, rfl, hinv dp rfl⟩
    unfold merc_sabre.set_automaton.automaton.State.new
    simp only [hlab, Std.bind_ok, core.option.Option.expect, ofOption]

private theorem wf_of_atArgs {ar : F → ℕ} :
    ∀ {args : List (Pat F)} {i : ℕ} {p : Pat F},
      Pat.WFArgs ar args → Pat.atArgs args i [] = some p → p.WF ar
  | [], _, _, _, h => by simp [Pat.atArgs] at h
  | _ :: _, 0, _, _, h => by simp [Pat.atArgs] at h
  | a :: _, 1, _, ⟨ha, _⟩, h => by
    simp [Pat.atArgs, Pat.at] at h
    exact h ▸ ha
  | _ :: ts, i + 2, _, ⟨_, hts⟩, h => wf_of_atArgs hts h

private theorem wf_of_mem_reduce {ar : F → ℕ} {A : Finset (At F)} {f : F} {l : Position} {x : At F}
    (hA : ∀ a ∈ A, a.pat ≠ .omega ∧ a.pat.WF ar) (hx : x ∈ reduce ar A f l) :
    x.pat ≠ .omega ∧ x.pat.WF ar := by
  unfold reduce at hx
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion] at hx
  rcases hx with ⟨hxA, -⟩ | ⟨a, ⟨haA, -⟩, i, -, hx⟩
  · exact hA x hxA
  · split at hx
    · rename_i p hp
      split_ifs at hx with hω
      · simp at hx
      · rw [Finset.mem_singleton] at hx
        rw [hx]
        refine ⟨hω, ?_⟩
        obtain ⟨-, hwf⟩ := hA a haA
        cases hpat : a.pat with
        | omega => simp [hpat, argAt, Pat.at] at hp
        | app g args =>
          rw [hpat] at hp hwf
          exact wf_of_atArgs hwf.2 hp
    · simp at hx

private theorem prefix_of_append_prefix {p a b : Position} (h : p ++ a <+: p ++ b) : a <+: b := by
  obtain ⟨t, ht⟩ := h
  rw [List.append_assoc] at ht
  exact ⟨t, List.append_cancel_left ht⟩

private theorem comparable_append_left {p a b : Position} (h : Position.Comparable a b) :
    Position.Comparable (p ++ a) (p ++ b) := by
  rcases h with ⟨t, ht⟩ | ⟨t, ht⟩
  · exact Or.inl ⟨t, by rw [List.append_assoc, ht]⟩
  · exact Or.inr ⟨t, by rw [List.append_assoc, ht]⟩

private theorem nodup_drop_of_prefix {k : ℕ} {p : Position} (hp : p.length = k) :
    ∀ {xs : List Position}, xs.Nodup → (∀ q ∈ xs, p <+: q) → (xs.map (List.drop k)).Nodup
  | [], _, _ => List.nodup_nil
  | x :: xs, hnd, hpre => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_drop_of_prefix hp hnd.2 fun q hq => hpre q (List.mem_cons_of_mem _ hq)⟩
    intro hm
    rw [List.mem_map] at hm
    obtain ⟨y, hy, heq⟩ := hm
    have hx : p ++ x.drop k = x := hp ▸ List.prefix_iff_eq_append.1 (hpre x List.mem_cons_self)
    have hy' : p ++ y.drop k = y :=
      hp ▸ List.prefix_iff_eq_append.1 (hpre y (List.mem_cons_of_mem _ hy))
    have hxy : x = y := by rw [← hx, ← hy', heq]
    exact hnd.1 (hxy ▸ hy)

/-- **Invariant preservation** (`DeriveTransitionPreservesInvSpec`): under `ReachableInv ar s`,
every `Goals gs` destination wrapped in `State::new gs` succeeds with `s'.match_goals = gs` and
again satisfies `ReachableInv ar`. -/
theorem derive_transition_preserves_inv_spec (ar : DataFunctionSymbol → ℕ) :
    DeriveTransitionPreservesInvSpec ar := by
  intro s symbol arity rules hreach hs hts har hrules hwfr
  have hinv : StepInv ar s := hreach.toStepInv
  obtain ⟨⟨y1, y2, y3⟩, hy, hd, hdc, -, htu, htr, hgu, hgr, -⟩ :=
    deriv_loop_ok ar s symbol arity har hinv hs
  have hcd : merc_sabre.set_automaton.automaton.State.compute_derivative s symbol arity =
      ok ⟨y1, y2, y3⟩ := by
    unfold merc_sabre.set_automaton.automaton.State.compute_derivative
    rw [hy]
    simp only [Std.bind_ok, Std.uncurry_apply_pair]
  have hgood : ∀ g ∈ s.match_goals.val, GoalOK ar g := fun g hg =>
    ⟨(hinv.distinct g hg).1, (hinv.distinct g hg).2, (hinv.obl hg)⟩
  obtain ⟨hder, -⟩ := drel_deriv ar _ _ _ _ _ _ hgood hd
  obtain ⟨o, ho, -, -⟩ := outputs_loop_ok ⟨y1, y2, y3⟩
  have hlen : y2.val.length + y3.val.length ≤ Std.Usize.max := by
    have := drel_len_sum hd
    have := s.match_goals.property
    scalar_tac
  obtain ⟨nmg, hn, hnc⟩ := newgoals_loop_ok y3 y2 hlen
  have hnabs : nmg.val.map (absGoal) = (y2.val ++ y3.val).map (absGoal) :=
    forall₂_map hnc (fun x y h => absGoal_of_goalClone h)
  have hX : absGoals nmg.val =
      deriv ar ∅ (absGoals s.match_goals.val) (toPos s.label) (symbol) := by
    rw [← hder, absGoals, hnabs, absGoals]
  have hne_nmg : ∀ g ∈ nmg.val, g.obligations.val ≠ [] := by
    intro g hg h0
    have hG : absGoal g ∈ deriv ar ∅ (absGoals s.match_goals.val) (toPos s.label) symbol := by
      rw [← hX]; exact (mem_absGoals _ _).2 ⟨g, hg, rfl⟩
    simp only [deriv, Finset.biUnion_empty, Finset.union_empty, Finset.mem_union,
      Finset.mem_filter] at hG
    rcases hG with ⟨hGs, -⟩ | ⟨-, hneG⟩
    · obtain ⟨g0, hg0, hge⟩ := (mem_absGoals _ _).1 hGs
      have h1 : (absGoal g0).1 = ∅ := by rw [hge]; simp [absGoal, h0]
      obtain ⟨mo, hmo⟩ := List.exists_mem_of_ne_nil _ (hinv.distinct g0 hg0).2
      have h2 : absObl mo ∈ (absGoal g0).1 := (mem_absGoal_obl _ _).2 ⟨mo, hmo, rfl⟩
      rw [h1] at h2; exact Finset.notMem_empty _ h2
    · exact hneG (by simp [absGoal, h0])
  have hS := shyp_of_stepInv ar s hinv
  have hshort := short_of_deriv ar (symbol) Std.Usize.max (fun G hG => by
      obtain ⟨g, hg, rfl⟩ := (mem_absGoals _ _).1 hG
      have hgb := hinv.bounded.2 g hg
      refine ⟨(bounded_iff _).1 hgb.1, fun a ha => ?_⟩
      obtain ⟨mo, hmo, rfl⟩ := (mem_absGoal_obl _ _).1 ha
      exact (bounded_iff _).1 (hgb.2 mo hmo)) hs.1
  have hb : ∀ g ∈ nmg.val, GoalBounded g := by
    intro g hg
    have hG : absGoal g ∈ deriv ar ∅ (absGoals s.match_goals.val) (toPos s.label)
        (symbol) := by
      rw [← hX]; exact (mem_absGoals _ _).2 ⟨g, hg, rfl⟩
    obtain ⟨h1, h2⟩ := hshort _ hG
    refine ⟨(bounded_iff _).2 h1, fun mo hmo => (bounded_iff _).2 ?_⟩
    exact h2 (absObl mo) ((mem_absGoal_obl _ _).2 ⟨mo, hmo, rfl⟩)
  have hobl_nmg : OblGood nmg.val := by
    intro g0 hg0
    obtain ⟨g1, hg1, hc⟩ := forall₂_right hnc hg0
    have h1 : OblGood (y2.val ++ y3.val) := fun x hx =>
      (List.mem_append.1 hx).elim (hgu x) (hgr x)
    obtain ⟨hnd1, hdom1⟩ := h1 g1 hg1
    have hpos_eq : g0.obligations.val.map (toPos ·.position) =
        g1.obligations.val.map (toPos ·.position) :=
      forall₂_map hc.1 (fun _ _ h => by simp [toPos_eq, h.2.1])
    refine ⟨by rw [hpos_eq]; exact hnd1, fun mo hmo => ?_⟩
    obtain ⟨mo1, hmo1, hxy⟩ := forall₂_right hc.1 hmo
    rw [hxy.2.2]
    exact hdom1 mo1 hmo1
  have hrule_nmg : ∀ g0 ∈ nmg.val,
      Dom g0.announcement.rule.lhs ∧ toPat g0.announcement.rule.lhs ≠ .omega ∧
        (toPat g0.announcement.rule.lhs).WF ar := by
    intro g0 hg0
    obtain ⟨g1, hg1, hc⟩ := forall₂_right hnc hg0
    obtain ⟨g2, hg2, he⟩ := (List.mem_append.1 hg1).elim (htu g1) (htr g1)
    simp only [ruleAnn, Prod.mk.injEq] at he
    have hr : g0.announcement.rule = g2.announcement.rule := hc.2.2.2.trans he.1
    rw [hr]
    exact (hinv.wf g2 hg2).1
  have hwf_nmg : ∀ g0 ∈ nmg.val, ∀ mo ∈ g0.obligations.val,
      Dom mo.pattern ∧ toPat mo.pattern ≠ .omega ∧ (toPat mo.pattern).WF ar := by
    intro g0 hg0 mo hmo
    refine ⟨(hobl_nmg g0 hg0).2 mo hmo, ?_⟩
    have hG : absGoal g0 ∈ deriv ar ∅ (absGoals s.match_goals.val) (toPos s.label) symbol := by
      rw [← hX]; exact (mem_absGoals _ _).2 ⟨g0, hg0, rfl⟩
    have ha : absObl mo ∈ (absGoal g0).obligations := (mem_absGoal_obl _ _).2 ⟨mo, hmo, rfl⟩
    rcases mem_deriv0 hG with ⟨hGs, -⟩ | ⟨G, hGs, -, hGeq⟩
    · obtain ⟨g2, hg2, hge⟩ := (mem_absGoals _ _).1 hGs
      rw [← hge] at ha
      obtain ⟨mo2, hmo2, hmoe⟩ := (mem_absGoal_obl _ _).1 ha
      have hpat : toPat mo.pattern = toPat mo2.pattern := congrArg At.pat hmoe.symm
      rw [hpat]
      exact ⟨((hinv.wf g2 hg2).2 mo2 hmo2).2.1, ((hinv.wf g2 hg2).2 mo2 hmo2).2.2⟩
    · obtain ⟨g2, hg2, hge⟩ := (mem_absGoals _ _).1 hGs
      rw [hGeq] at ha
      exact wf_of_mem_reduce (fun a haG => by
        rw [← hge] at haG
        obtain ⟨mo2, hmo2, hmoe⟩ := (mem_absGoal_obl _ _).1 haG
        rw [← hmoe]
        exact ⟨((hinv.wf g2 hg2).2 mo2 hmo2).2.1, ((hinv.wf g2 hg2).2 mo2 hmo2).2.2⟩) ha
  have hpos_nmg : ∀ g0 ∈ nmg.val, ∀ mo ∈ g0.obligations.val,
      (∃ gs0 ∈ s.match_goals.val, ∃ ms0 ∈ gs0.obligations.val,
          toPos mo.position = toPos ms0.position ∧ toPos ms0.position ≠ toPos s.label) ∨
      ∃ j, toPos mo.position = toPos s.label ++ [j] := by
    intro g0 hg0 mo hmo
    have hG : absGoal g0 ∈ deriv ar ∅ (absGoals s.match_goals.val) (toPos s.label) symbol := by
      rw [← hX]; exact (mem_absGoals _ _).2 ⟨g0, hg0, rfl⟩
    have ha : absObl mo ∈ (absGoal g0).obligations := (mem_absGoal_obl _ _).2 ⟨mo, hmo, rfl⟩
    rcases mem_deriv0 hG with ⟨hGs, hnl⟩ | ⟨G, hGs, -, hGeq⟩
    · obtain ⟨g2, hg2, hge⟩ := (mem_absGoals _ _).1 hGs
      rw [← hge] at ha hnl
      obtain ⟨mo2, hmo2, hmoe⟩ := (mem_absGoal_obl _ _).1 ha
      have hpe : toPos mo.position = toPos mo2.position := congrArg At.pos hmoe.symm
      have hne_l : toPos mo2.position ≠ toPos s.label := fun heq =>
        hnl ((mem_pos _ _).2 ⟨absObl mo2, (mem_absGoal_obl _ _).2 ⟨mo2, hmo2, rfl⟩, heq⟩)
      exact Or.inl ⟨g2, hg2, mo2, hmo2, hpe, hne_l⟩
    · obtain ⟨g2, hg2, hge⟩ := (mem_absGoals _ _).1 hGs
      rw [hGeq] at ha
      rcases mem_reduce ha with ⟨haG, hne_l⟩ | ⟨-, j, hj⟩
      · rw [← hge] at haG
        obtain ⟨mo2, hmo2, hmoe⟩ := (mem_absGoal_obl _ _).1 haG
        have hpe : toPos mo.position = toPos mo2.position := congrArg At.pos hmoe.symm
        exact Or.inl ⟨g2, hg2, mo2, hmo2, hpe, by rw [← hpe]; exact hne_l⟩
      · exact Or.inr ⟨j, hj⟩
  obtain ⟨dests, hbd, -, -, -, -, hdg_dest, -⟩ := build_destinations_ok ar (symbol) s.label arity
    rules nmg har (hX ▸ xhyp_of_shyp ar _ _ hS) (hX ▸ cmpHyp_of_shyp ar _ hS) hne_nmg hb hs.1
    (new_goals_size ar s symbol arity rules har hinv hts y2 y3 hdc nmg hnc)
  obtain ⟨s1, hs1, hperm⟩ := sort_dests_ok dests.slice
  refine ⟨o, ⟨s1⟩, ?_, ?_⟩
  · unfold merc_sabre.set_automaton.automaton.State.derive_transition
    simp only [hcd, ho, hn, hbd, Std.bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true,
      ite_false, Std.lift, alloc.vec.Vec.deref_mut, hs1]
  · intro d hd gs hgs
    obtain ⟨hroot_gs, hgoals_gs⟩ := destGood_perm hperm.symm hdg_dest d hd gs hgs
    have hbelow_gs : ∀ g ∈ gs.val, ∀ mo ∈ g.obligations.val,
        Position.Below (toPos mo.position) (toPos g.announcement.position) := by
      intro g hg mo hmo
      rcases hgoals_gs g hg with ⟨-, -, -, -, -, hobl⟩ | ⟨g0, hg0, -, hp, hobl, hpre0⟩
      · have hm : (mo.pattern, toPos mo.position) ∈
            g.obligations.val.map (fun mo => (mo.pattern, toPos mo.position)) :=
          List.mem_map_of_mem hmo
        rw [hobl, List.mem_singleton, Prod.mk.injEq] at hm
        rw [hm.2]
        exact List.prefix_refl _
      · have hm : (mo.pattern, toPos mo.position) ∈
            g.obligations.val.map (fun mo => (mo.pattern, toPos mo.position)) :=
          List.mem_map_of_mem hmo
        rw [hobl, List.mem_map] at hm
        obtain ⟨mo0, hmo0, hme⟩ := hm
        simp only [Prod.mk.injEq] at hme
        have hbel0 : toPos g0.announcement.position <+: toPos mo0.position := by
          have hG : absGoal g0 ∈ deriv ar ∅ (absGoals s.match_goals.val) (toPos s.label) symbol := by
            rw [← hX]; exact (mem_absGoals _ _).2 ⟨g0, hg0, rfl⟩
          exact (xhyp_of_shyp ar (patterns rules.val) symbol hS).below _ hG (absObl mo0)
            ((mem_absGoal_obl _ _).2 ⟨mo0, hmo0, rfl⟩)
        have hcat_mo : toPos d.1 ++ toPos mo.position = toPos mo0.position := by
          rw [← hme.2]
          exact List.prefix_iff_eq_append.1 (hpre0 mo0 hmo0)
        rw [← hp, ← hcat_mo] at hbel0
        exact prefix_of_append_prefix hbel0
    have hdist_gs : ∀ g ∈ gs.val,
        (g.obligations.val.map (toPos ·.position)).Nodup ∧ g.obligations.val ≠ [] := by
      intro g hg
      rcases hgoals_gs g hg with ⟨-, -, -, -, -, hobl⟩ | ⟨g0, hg0, -, -, hobl, hpre0⟩
      · have hpos_m : g.obligations.val.map (toPos ·.position) = [toPos g.announcement.position] := by
          have := congrArg (List.map Prod.snd) hobl
          simpa [List.map_map, Function.comp_def] using this
        refine ⟨by rw [hpos_m]; exact List.nodup_singleton _, fun h0 => by simp [h0] at hpos_m⟩
      · have hpos_m : g.obligations.val.map (toPos ·.position) =
            (g0.obligations.val.map (toPos ·.position)).map (List.drop (toPos d.1).length) := by
          have := congrArg (List.map Prod.snd) hobl
          simpa [List.map_map, Function.comp_def] using this
        refine ⟨?_, fun h0 => ?_⟩
        · rw [hpos_m]
          exact nodup_drop_of_prefix rfl (hobl_nmg g0 hg0).1 fun q hq => by
            obtain ⟨mo0, hmo0, rfl⟩ := List.mem_map.1 hq
            exact hpre0 mo0 hmo0
        · have hlen0 := congrArg List.length hpos_m
          simp only [h0, List.map_nil, List.length_nil, List.length_map] at hlen0
          exact hne_nmg g0 hg0 (List.eq_nil_of_length_eq_zero hlen0.symm)
    have hwf_gs : ∀ g ∈ gs.val,
        (Dom g.announcement.rule.lhs ∧ toPat g.announcement.rule.lhs ≠ .omega ∧
          (toPat g.announcement.rule.lhs).WF ar) ∧
        ∀ mo ∈ g.obligations.val, Dom mo.pattern ∧ toPat mo.pattern ≠ .omega ∧
          (toPat mo.pattern).WF ar := by
      intro g hg
      rcases hgoals_gs g hg with ⟨hr, -, -, -, -, hobl⟩ | ⟨g0, hg0, hr, -, hobl, -⟩
      · refine ⟨hwfr _ hr, fun mo hmo => ?_⟩
        have hm : (mo.pattern, toPos mo.position) ∈
            g.obligations.val.map (fun mo => (mo.pattern, toPos mo.position)) :=
          List.mem_map_of_mem hmo
        rw [hobl, List.mem_singleton, Prod.mk.injEq] at hm
        rw [hm.1]
        exact hwfr _ hr
      · refine ⟨hr ▸ hrule_nmg g0 hg0, fun mo hmo => ?_⟩
        have hm : (mo.pattern, toPos mo.position) ∈
            g.obligations.val.map (fun mo => (mo.pattern, toPos mo.position)) :=
          List.mem_map_of_mem hmo
        rw [hobl, List.mem_map] at hm
        obtain ⟨mo0, hmo0, hme⟩ := hm
        simp only [Prod.mk.injEq] at hme
        rw [← hme.1]
        exact hwf_nmg g0 hg0 mo0 hmo0
    have hbd_gs : ∀ g ∈ gs.val, GoalBounded g := by
      intro g hg
      rcases hgoals_gs g hg with ⟨-, j, -, -, hp, hobl⟩ | ⟨g0, hg0, -, hp, hobl, -⟩
      · have hba : Bounded g.announcement.position := by
          rw [bounded_iff]
          have hl := congrArg List.length hp
          simp only [List.length_append, List.length_singleton] at hl
          have := hs.1
          scalar_tac
        refine ⟨hba, fun mo hmo => ?_⟩
        have hm : (mo.pattern, toPos mo.position) ∈
            g.obligations.val.map (fun mo => (mo.pattern, toPos mo.position)) :=
          List.mem_map_of_mem hmo
        rw [hobl, List.mem_singleton, Prod.mk.injEq] at hm
        rw [bounded_iff, hm.2, ← bounded_iff]
        exact hba
      · have hba : Bounded g.announcement.position := by
          rw [bounded_iff]
          have hl := congrArg List.length hp
          simp only [List.length_append] at hl
          have := (bounded_iff _).1 (hb g0 hg0).1
          scalar_tac
        refine ⟨hba, fun mo hmo => ?_⟩
        have hm : (mo.pattern, toPos mo.position) ∈
            g.obligations.val.map (fun mo => (mo.pattern, toPos mo.position)) :=
          List.mem_map_of_mem hmo
        rw [hobl, List.mem_map] at hm
        obtain ⟨mo0, hmo0, hme⟩ := hm
        simp only [Prod.mk.injEq] at hme
        rw [bounded_iff, ← hme.2]
        have := (bounded_iff _).1 ((hb g0 hg0).2 mo0 hmo0)
        simp only [List.length_drop]
        scalar_tac
    have hlift_pos : ∀ g ∈ gs.val, ∀ mo ∈ g.obligations.val,
        (∃ gs0 ∈ s.match_goals.val, ∃ ms0 ∈ gs0.obligations.val,
            toPos d.1 ++ toPos mo.position = toPos ms0.position ∧
            toPos ms0.position ≠ toPos s.label) ∨
        ∃ j, toPos d.1 ++ toPos mo.position = toPos s.label ++ [j] := by
      intro g hg mo hmo
      rcases hgoals_gs g hg with ⟨-, j, -, -, hp, hobl⟩ | ⟨g0, hg0, -, -, hobl, hpre0⟩
      · have hm : (mo.pattern, toPos mo.position) ∈
            g.obligations.val.map (fun mo => (mo.pattern, toPos mo.position)) :=
          List.mem_map_of_mem hmo
        rw [hobl, List.mem_singleton, Prod.mk.injEq] at hm
        exact Or.inr ⟨j, by rw [hm.2]; exact hp⟩
      · have hm : (mo.pattern, toPos mo.position) ∈
            g.obligations.val.map (fun mo => (mo.pattern, toPos mo.position)) :=
          List.mem_map_of_mem hmo
        rw [hobl, List.mem_map] at hm
        obtain ⟨mo0, hmo0, hme⟩ := hm
        simp only [Prod.mk.injEq] at hme
        have hcat : toPos d.1 ++ toPos mo.position = toPos mo0.position := by
          rw [← hme.2]
          exact List.prefix_iff_eq_append.1 (hpre0 mo0 hmo0)
        rw [hcat]
        exact hpos_nmg g0 hg0 mo0 hmo0
    have hanti_gs : ∀ g1 ∈ gs.val, ∀ mo1 ∈ g1.obligations.val,
        ∀ g2 ∈ gs.val, ∀ mo2 ∈ g2.obligations.val,
        Position.Comparable (toPos mo1.position) (toPos mo2.position) →
          toPos mo1.position = toPos mo2.position := by
      intro g1 hg1 mo1 hmo1 g2 hg2 mo2 hmo2 hcmp
      have hcmp' : Position.Comparable (toPos d.1 ++ toPos mo1.position)
          (toPos d.1 ++ toPos mo2.position) := comparable_append_left hcmp
      have heq_cat : toPos d.1 ++ toPos mo1.position = toPos d.1 ++ toPos mo2.position := by
        rcases hlift_pos g1 hg1 mo1 hmo1 with ⟨gs1, hgs1, ms1, hms1, hp1, hne1⟩ | ⟨j1, hp1⟩
        · rcases hlift_pos g2 hg2 mo2 hmo2 with ⟨gs2, hgs2, ms2, hms2, hp2, -⟩ | ⟨j2, hp2⟩
          · rw [hp1, hp2] at hcmp' ⊢
            exact hreach.antichain gs1 hgs1 ms1 hms1 gs2 hgs2 ms2 hms2 hcmp'
          · rw [hp1, hp2] at hcmp'
            exact absurd (Or.symm hcmp')
              (not_cmp_arg (fun hc => hinv.comparable_label gs1 hgs1 ms1 hms1 (Or.symm hc)) hne1 j2)
        · rcases hlift_pos g2 hg2 mo2 hmo2 with ⟨gs2, hgs2, ms2, hms2, hp2, hne2⟩ | ⟨j2, hp2⟩
          · rw [hp1, hp2] at hcmp'
            exact absurd hcmp'
              (not_cmp_arg (fun hc => hinv.comparable_label gs2 hgs2 ms2 hms2 (Or.symm hc)) hne2 j1)
          · rw [hp1, hp2] at hcmp' ⊢
            rcases hcmp' with ⟨t, ht⟩ | ⟨t, ht⟩
            · have hlen_t : t.length = 0 := by
                have := congrArg List.length ht
                simp only [List.length_append, List.length_singleton] at this
                scalar_tac
              rw [List.eq_nil_of_length_eq_zero hlen_t, List.append_nil] at ht
              exact ht.symm
            · have hlen_t : t.length = 0 := by
                have := congrArg List.length ht
                simp only [List.length_append, List.length_singleton] at this
                scalar_tac
              rw [List.eq_nil_of_length_eq_zero hlen_t, List.append_nil] at ht
              exact ht
      exact List.append_cancel_left heq_cat
    obtain ⟨s', hs', hmg', hlab'⟩ := state_new_ok gs hbd_gs (fun g hg => (hdist_gs g hg).2) hroot_gs
    refine ⟨s', hs', hmg', ?_⟩
    obtain ⟨g_r, hg_r, hgr_root, mo_r, hmo_r, hlab_eq⟩ := hlab'
    have hbd_lab : Bounded s'.label := by
      rw [bounded_iff, ← hlab_eq, ← bounded_iff]
      exact (hbd_gs g_r hg_r).2 mo_r hmo_r
    refine {
      below := by rw [hmg']; exact hbelow_gs
      distinct := by rw [hmg']; exact hdist_gs
      wf := by rw [hmg']; exact hwf_gs
      label := by rw [hmg']; exact ⟨g_r, hg_r, hgr_root, mo_r, hmo_r, hlab_eq⟩
      comparable_label := by
        rw [hmg']
        intro g hg mo hmo hcmp
        rw [← hlab_eq] at hcmp ⊢
        exact hanti_gs g hg mo hmo g_r hg_r mo_r hmo_r hcmp
      bounded := ⟨hbd_lab, by rw [hmg']; exact hbd_gs⟩
      antichain := by rw [hmg']; exact hanti_gs
    }

end MercVerified.Sabre.Proofs
