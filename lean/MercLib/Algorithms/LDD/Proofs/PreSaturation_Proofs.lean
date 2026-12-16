module

public import MercLib.Algorithms.LDD.PreSaturation
import all MercLib.Theory.LDD.Proofs.Ldd_Proofs
import all MercLib.Algorithms.LDD.Proofs.SetOperations_Proofs
import all MercLib.Algorithms.LDD.Proofs.Relational_Proofs
import all MercLib.Algorithms.LDD.Proofs.Reachability_Proofs
import Mathlib.Data.Set.Card

@[expose] public section

/-!
# Proofs: constrained backward saturation on list decision diagrams

Machine-generated; may be freely edited or regenerated (see AGENTS.md). The headline theorems are
stated in `Challenges/LDD.lean` (human-vetted).
-/

namespace MercLib.LDD

variable {α : Type*}

/-! ## Constrained backward reachable sets -/

/-- `S` is closed under backward steps within `C` by the events of `E` whose `top` is at least
    `p`. -/
private def ClosedPre (E : List (Event α)) (p : ℕ) (C S : Set (List α)) : Prop :=
  ∀ e ∈ E, p ≤ e.top → ∀ x ∈ C, ∀ y ∈ S, e.Fires p x y → x ∈ S

/-- `S` is closed under backward steps within `C` by the events of `E` below position `p`. -/
private def ClosedPreBelow (E : List (Event α)) (p : ℕ) (C S : Set (List α)) : Prop :=
  ∀ e ∈ E, p < e.top → ∀ x ∈ C, ∀ y ∈ S, e.Fires p x y → x ∈ S

private theorem subset_preSat {E : List (Event α)} {p : ℕ} {C X : Set (List α)} :
    X ⊆ PreSat E p C X :=
  fun _ hx => ReachPre.base hx

private theorem preSat_closed {E : List (Event α)} {p : ℕ} {C X : Set (List α)} :
    ClosedPre E p C (PreSat E p C X) :=
  fun e he hp _ hxC _ hy hf => ReachPre.step e he hp hxC hf hy

private theorem preSat_min {E : List (Event α)} {p : ℕ} {C X S : Set (List α)} (hX : X ⊆ S)
    (hS : ClosedPre E p C S) : PreSat E p C X ⊆ S := by
  intro x hx
  induction hx with
  | base hx => exact hX hx
  | step e he hp hxC hf _ ih => exact hS e he hp _ hxC _ ih hf

private theorem preSat_mono {E : List (Event α)} {p : ℕ} {C X Y : Set (List α)} (h : X ⊆ Y) :
    PreSat E p C X ⊆ PreSat E p C Y :=
  preSat_min (h.trans subset_preSat) preSat_closed

private theorem eq_preSat_of_closed {E : List (Event α)} {p : ℕ} {C X Y : Set (List α)}
    (h1 : X ⊆ Y) (h2 : Y ⊆ PreSat E p C X) (hc : ClosedPre E p C Y) : Y = PreSat E p C X :=
  Set.Subset.antisymm h2 (preSat_min h1 hc)

private theorem preSat_subset_union {E : List (Event α)} {p : ℕ} {C X : Set (List α)} :
    PreSat E p C X ⊆ X ∪ C :=
  preSat_min Set.subset_union_left fun _ _ _ _ hxC _ _ _ => Or.inr hxC

private theorem preSat_empty_right {E : List (Event α)} {p : ℕ} {C : Set (List α)} :
    PreSat E p C (∅ : Set (List α)) = ∅ :=
  Set.eq_empty_of_subset_empty (preSat_min subset_rfl fun _ _ _ _ _ _ hy _ => by simp at hy)

private theorem preSat_empty_left {E : List (Event α)} {p : ℕ} {X : Set (List α)} :
    PreSat E p (∅ : Set (List α)) X = X :=
  Set.Subset.antisymm
    (preSat_min subset_rfl fun _ _ _ _ hxC _ _ _ => by simp at hxC) subset_preSat

/-- The predecessors of `X` within `C` under `e`. -/
private def pre (e : Event α) (p : ℕ) (C X : Set (List α)) : Set (List α) :=
  {x | x ∈ C ∧ ∃ y ∈ X, e.Fires p x y}

namespace Ldd

private theorem denote_finite : ∀ X : Ldd α, X.denote.Finite
  | zero => Set.finite_empty
  | one => Set.finite_singleton []
  | node _ d r => ((denote_finite d).image _).union (denote_finite r)

private theorem preSat_finite {E : List (Event α)} {p : ℕ} {C X : Ldd α} :
    (PreSat E p C.denote X.denote).Finite :=
  ((denote_finite X).union (denote_finite C)).subset preSat_subset_union

private theorem preSat_end [LinearOrder α] {E : List (Event α)} {n p : ℕ}
    (hE : ∀ e ∈ E, e.WellFormed n) (h : n - p = 0) {C X : Set (List α)} :
    PreSat E p C X = X := by
  refine Set.Subset.antisymm (preSat_min subset_rfl ?_) subset_preSat
  intro e he hle x _ y hy hf
  have hlen := (hE e he).1
  have hacc : e.access = [] := List.eq_nil_of_length_eq_zero (by omega)
  have htop : e.top - p = 0 := by omega
  simp only [Event.Fires, Event.metaAt, htop, hacc, List.replicate_zero, List.nil_append,
    apply_nil] at hf
  obtain ⟨_, -, -, rfl⟩ := hf
  exact hy

/-! ## Firing events backward -/

variable [LinearOrder α]

private theorem predecessors_event {e : Event α} {p k : ℕ} {C X : Ldd α} (hX : X.WellFormed k)
    (hC : C.WellFormed k) (hm : e.top - p + e.access.length ≤ k)
    (hR : e.rel.WellFormed (relWidth e.access)) :
    (predecessors (e.metaAt p) X e.rel C).WellFormed k ∧
      (predecessors (e.metaAt p) X e.rel C).denote = pre e p C.denote X.denote := by
  have hR' : e.rel.WellFormed (relWidth (e.metaAt p)) := by rwa [relWidth_metaAt]
  obtain ⟨hw, hd⟩ :=
    predecessorsCorrect (e.metaAt p) X e.rel C k (by rw [length_metaAt]; exact hm) hX hC hR'
  refine ⟨hw, ?_⟩
  rw [hd]
  ext x
  simp only [pre, Event.Fires, Set.mem_ofPred_eq]

private theorem firePre_correct {e : Event α} {p k : ℕ} {C X : Ldd α} (hX : X.WellFormed k)
    (hC : C.WellFormed k) (hm : e.top - p + e.access.length ≤ k)
    (hR : e.rel.WellFormed (relWidth e.access)) :
    (firePre p C X e).WellFormed k ∧
      (firePre p C X e).denote = X.denote ∪ pre e p C.denote X.denote := by
  obtain ⟨hw, hd⟩ := predecessors_event hX hC hm hR
  obtain ⟨hw', hd'⟩ := unionCorrect X _ k hX hw
  exact ⟨hw', by rw [firePre, hd', hd]⟩

private theorem chainPre_fold {p k : ℕ} (C : Ldd α) (hC : C.WellFormed k) :
    ∀ (L : List (Event α)) (S : Ldd α), EventsFit L p k → S.WellFormed k →
      (L.foldl (firePre p C) S).WellFormed k ∧ S.denote ⊆ (L.foldl (firePre p C) S).denote ∧
      (∀ T : Set (List α), S.denote ⊆ T → (∀ e ∈ L, pre e p C.denote T ⊆ T) →
        (L.foldl (firePre p C) S).denote ⊆ T) ∧
      ((L.foldl (firePre p C) S).denote = S.denote →
        ∀ e ∈ L, pre e p C.denote S.denote ⊆ S.denote)
  | [], S, _, hS => ⟨hS, subset_rfl, fun _ h _ => h, fun _ e he => by simp at he⟩
  | e :: L, S, hL, hS => by
    obtain ⟨hw, hd⟩ := firePre_correct (e := e) (p := p) hS hC (hL e (List.mem_cons_self ..)).1
      (hL e (List.mem_cons_self ..)).2
    obtain ⟨ih1, ih2, ih3, ih4⟩ := chainPre_fold C hC L (firePre p C S e)
      (fun e' he' => hL e' (List.mem_cons_of_mem _ he')) hw
    simp only [List.foldl_cons]
    have hsub : S.denote ⊆ (firePre p C S e).denote := by rw [hd]; exact Set.subset_union_left
    refine ⟨ih1, hsub.trans ih2, ?_, ?_⟩
    · intro T hST hT
      refine ih3 T ?_ (fun e' he' => hT e' (List.mem_cons_of_mem _ he'))
      rw [hd]
      rintro x (hx | ⟨hxC, y, hy, hf⟩)
      · exact hST hx
      · exact hT e (List.mem_cons_self ..) ⟨hxC, y, hST hy, hf⟩
    · intro heq
      have hfe : (firePre p C S e).denote = S.denote :=
        Set.Subset.antisymm (heq ▸ ih2) hsub
      intro e' he'
      rcases List.mem_cons.mp he' with he'' | he'
      · intro x hx
        rw [he''] at hx
        have : x ∈ (firePre p C S e).denote := by rw [hd]; exact Or.inr hx
        rwa [hfe] at this
      · have := ih4 (by rw [heq, hfe]) e' he'
        rwa [hfe] at this

private theorem firePreTop_eq (E : List (Event α)) (p : ℕ) (C S : Ldd α) :
    firePreTop E p C S = (E.filter (fun e => e.top == p)).foldl (firePre p C) S := by
  unfold firePreTop
  simp [List.forIn_pure_yield_eq_foldl]

private theorem firePreTop_facts {E : List (Event α)} {n p : ℕ} (hE : ∀ e ∈ E, e.WellFormed n)
    {C S : Ldd α} (hC : C.WellFormed (n - p)) (hS : S.WellFormed (n - p)) :
    (firePreTop E p C S).WellFormed (n - p) ∧ S.denote ⊆ (firePreTop E p C S).denote ∧
      (∀ T : Set (List α), S.denote ⊆ T → ClosedPre E p C.denote T →
        (firePreTop E p C S).denote ⊆ T) ∧
      ((firePreTop E p C S).denote = S.denote →
        ∀ e ∈ E, e.top = p → pre e p C.denote S.denote ⊆ S.denote) := by
  rw [firePreTop_eq]
  have hL : EventsFit (E.filter (fun e => e.top == p)) p (n - p) := by
    intro e he
    obtain ⟨he, htop⟩ := List.mem_filter.mp he
    have htop : e.top = p := by simpa using htop
    exact ⟨by have := (hE e he).1; omega, (hE e he).2⟩
  obtain ⟨hw, hsub, hbound, hfix⟩ := chainPre_fold C hC _ S hL hS
  refine ⟨hw, hsub, fun T hST hT => hbound T hST fun e he x ⟨hxC, y, hy, hf⟩ => ?_,
    fun heq e he htop => hfix heq e (List.mem_filter.mpr ⟨he, by simp [htop]⟩)⟩
  obtain ⟨he, htop⟩ := List.mem_filter.mp he
  exact hT e he (by simp at htop; omega) x hxC y hy hf

private theorem closedPre_of_fixed {E : List (Event α)} {n p : ℕ} (hE : ∀ e ∈ E, e.WellFormed n)
    {C S : Ldd α} (hC : C.WellFormed (n - p)) (hS : S.WellFormed (n - p))
    (hcb : ClosedPreBelow E p C.denote S.denote) (hfix : (firePreTop E p C S).denote = S.denote) :
    ClosedPre E p C.denote S.denote := by
  intro e he hle x hxC y hy hf
  rcases Nat.lt_or_eq_of_le hle with hlt | htop
  · exact hcb e he hlt x hxC y hy hf
  · exact (firePreTop_facts hE hC hS).2.2.2 hfix e he htop.symm ⟨hxC, y, hy, hf⟩

/-! ## Walking `X` alongside `C` -/

private theorem lookup_of_lt {v w : α} {e s : Ldd α} {k : ℕ}
    (hC : (node w e s).WellFormed (k + 1)) (hvw : v < w) :
    (node w e s).lookup v = zero := by
  refine eq_zero_of_denote_empty (lookup_wf hC) ?_
  rw [lookup_denote hC]
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  exact not_mem_of_lt_node hC hvw y

private theorem lookup_node_of_lt {w b : α} {e s : Ldd α} (hwb : w < b) :
    (node w e s).lookup b = s.lookup b := by
  simp [lookup, ne_of_lt hwb]

private theorem zipSpineLeft_correct (f : Ldd α → Ldd α → Ldd α) {k : ℕ} :
    ∀ (X C : Ldd α), X.WellFormed (k + 1) → C.WellFormed (k + 1) →
      (∀ v d, (v, d) ∈ X.spine → (f d (C.lookup v)).WellFormed k) →
      (zipSpineLeft f X C).WellFormed (k + 1) ∧ ∀ z, z ∈ (zipSpineLeft f X C).denote ↔
        ∃ v y d, z = v :: y ∧ (v, d) ∈ X.spine ∧ y ∈ (f d (C.lookup v)).denote := by
  intro X C
  induction hsz : sizeOf X + sizeOf C using Nat.strong_induction_on generalizing X C with
  | _ m ih =>
    subst hsz
    intro hX hC hf
    match X, C with
    | zero, C =>
      have hz : zipSpineLeft f zero C = zero := by cases C <;> simp [zipSpineLeft]
      rw [hz]
      exact ⟨trivial, fun z => by simp [denote, spine]⟩
    | one, _ => exact absurd hX (by simp [WellFormed])
    | node .., one => exact absurd hC (by simp [WellFormed])
    | node v d r, zero =>
      obtain ⟨ih1, ih2⟩ := ih _ size_lt_left r zero rfl hX.2.2.1 trivial
        (fun b d' hm => hf b d' (spine_tail hm))
      have hfd := hf v d (spine_head ..)
      simp only [zipSpineLeft]
      refine ⟨wellFormed_mk hfd ih1 (headAbove_of_lt ih1 fun b y hx => ?_), fun z => ?_⟩
      · obtain ⟨b', y', d', heq, hm, -⟩ := (ih2 _).1 hx
        obtain ⟨rfl, rfl⟩ := List.cons.inj heq
        exact spine_lt hX.2.2.1 hX.2.2.2 hm
      · rw [denote_mk, Set.mem_union, ih2]
        constructor
        · rintro (⟨y, hy, rfl⟩ | ⟨b, y, d', rfl, hm, hy⟩)
          · exact ⟨v, y, d, rfl, spine_head .., hy⟩
          · exact ⟨b, y, d', rfl, spine_tail hm, hy⟩
        · rintro ⟨b, y, d', rfl, hm, hy⟩
          rcases spine_cases hm with ⟨rfl, rfl⟩ | hm
          · exact Or.inl ⟨y, hy, rfl⟩
          · exact Or.inr ⟨b, y, d', rfl, hm, hy⟩
    | node v d r, node w e s =>
      if hvw : v < w then
        obtain ⟨ih1, ih2⟩ := ih _ size_lt_left r (node w e s) rfl hX.2.2.1 hC
          (fun b d' hm => hf b d' (spine_tail hm))
        have hlv : (node w e s).lookup v = zero := lookup_of_lt hC hvw
        have hfd : (f d zero).WellFormed k := hlv ▸ hf v d (spine_head ..)
        simp only [zipSpineLeft, hvw, ↓reduceIte]
        refine ⟨wellFormed_mk hfd ih1 (headAbove_of_lt ih1 fun b y hx => ?_), fun z => ?_⟩
        · obtain ⟨b', y', d', heq, hm, -⟩ := (ih2 _).1 hx
          obtain ⟨rfl, rfl⟩ := List.cons.inj heq
          exact spine_lt hX.2.2.1 hX.2.2.2 hm
        · rw [denote_mk, Set.mem_union, ih2]
          constructor
          · rintro (⟨y, hy, rfl⟩ | ⟨b, y, d', rfl, hm, hy⟩)
            · exact ⟨v, y, d, rfl, spine_head .., by rwa [hlv]⟩
            · exact ⟨b, y, d', rfl, spine_tail hm, hy⟩
          · rintro ⟨b, y, d', rfl, hm, hy⟩
            rcases spine_cases hm with ⟨rfl, rfl⟩ | hm
            · exact Or.inl ⟨y, by rwa [hlv] at hy, rfl⟩
            · exact Or.inr ⟨b, y, d', rfl, hm, hy⟩
      else if hwv : w < v then
        have hlk : ∀ b d', (b, d') ∈ (node v d r).spine → (node w e s).lookup b = s.lookup b :=
          fun b d' hm => lookup_node_of_lt (lt_of_lt_of_le hwv (spine_le hX hm))
        obtain ⟨ih1, ih2⟩ := ih _ size_lt_right (node v d r) s rfl hX hC.2.2.1
          (fun b d' hm => hlk b d' hm ▸ hf b d' hm)
        simp only [zipSpineLeft, hvw, hwv, ↓reduceIte]
        refine ⟨ih1, fun z => (ih2 z).trans ⟨?_, ?_⟩⟩
        · rintro ⟨b, y, d', rfl, hm, hy⟩
          exact ⟨b, y, d', rfl, hm, by rwa [hlk b d' hm]⟩
        · rintro ⟨b, y, d', rfl, hm, hy⟩
          exact ⟨b, y, d', rfl, hm, by rwa [← hlk b d' hm]⟩
      else
        obtain rfl := eq_of_not_lt hvw hwv
        have hlk : ∀ b d', (b, d') ∈ r.spine → (node v e s).lookup b = s.lookup b :=
          fun b d' hm => lookup_node_of_lt (spine_lt hX.2.2.1 hX.2.2.2 hm)
        obtain ⟨ih1, ih2⟩ := ih _ size_lt_both r s rfl hX.2.2.1 hC.2.2.1
          (fun b d' hm => hlk b d' hm ▸ hf b d' (spine_tail hm))
        have hfd : (f d e).WellFormed k := by
          simpa [lookup] using hf v d (spine_head ..)
        simp only [zipSpineLeft, hvw, ↓reduceIte]
        refine ⟨wellFormed_mk hfd ih1 (headAbove_of_lt ih1 fun b y hx => ?_), fun z => ?_⟩
        · obtain ⟨b', y', d', heq, hm, -⟩ := (ih2 _).1 hx
          obtain ⟨rfl, rfl⟩ := List.cons.inj heq
          exact spine_lt hX.2.2.1 hX.2.2.2 hm
        · rw [denote_mk, Set.mem_union, ih2]
          constructor
          · rintro (⟨y, hy, rfl⟩ | ⟨b, y, d', rfl, hm, hy⟩)
            · exact ⟨v, y, d, rfl, spine_head .., by simpa [lookup] using hy⟩
            · exact ⟨b, y, d', rfl, spine_tail hm, by rwa [hlk b d' hm]⟩
          · rintro ⟨b, y, d', rfl, hm, hy⟩
            rcases spine_cases hm with ⟨rfl, rfl⟩ | hm
            · exact Or.inl ⟨y, by simpa [lookup] using hy, rfl⟩
            · exact Or.inr ⟨b, y, d', rfl, hm, by rwa [← hlk b d' hm]⟩

/-! ## Saturating the children -/

/-- The vectors `v :: y` with `(v, d)` on the spine of `X` and `y` in the constrained backward
    reachable set of `d` within `C.lookup v` at the next position. -/
private def ChildrenPreOf (E : List (Event α)) (p : ℕ) (C X : Ldd α) (z : List α) : Prop :=
  ∃ v y d, z = v :: y ∧ (v, d) ∈ X.spine ∧ y ∈ PreSat E (p + 1) (C.lookup v).denote d.denote

omit [LinearOrder α] in
private theorem reachPre_cons {E : List (Event α)} {p : ℕ} {C D : Set (List α)} (v : α)
    {x : List α} (h : ReachPre E (p + 1) {y | v :: y ∈ C} D x) :
    ReachPre E p C (List.cons v '' D) (v :: x) := by
  induction h with
  | base hx => exact ReachPre.base ⟨_, hx, rfl⟩
  | step e he hp hxC hf _ ih =>
    exact ReachPre.step e he (by omega) hxC ((fires_below (by omega)).2 ⟨v, _, _, rfl, rfl, hf⟩) ih

private theorem childrenPre_superset {E : List (Event α)} {p k : ℕ} {C X Y : Ldd α}
    (hX : X.WellFormed (k + 1)) (hY : ∀ z, z ∈ Y.denote ↔ ChildrenPreOf E p C X z) :
    X.denote ⊆ Y.denote := by
  intro z hz
  obtain ⟨v, y, d, rfl, hm, hy⟩ := (mem_denote_iff hX z).1 hz
  exact (hY _).2 ⟨v, y, d, rfl, hm, subset_preSat hy⟩

private theorem childrenPre_sound {E : List (Event α)} {p k : ℕ} {C X Y : Ldd α}
    (hX : X.WellFormed (k + 1)) (hC : C.WellFormed (k + 1))
    (hY : ∀ z, z ∈ Y.denote ↔ ChildrenPreOf E p C X z) :
    Y.denote ⊆ PreSat E p C.denote X.denote := by
  intro z hz
  obtain ⟨v, y, d, rfl, hm, hy⟩ := (hY z).1 hz
  rw [lookup_denote hC v] at hy
  refine preSat_mono ?_ (reachPre_cons v hy)
  rintro _ ⟨y', hy', rfl⟩
  exact (mem_denote_iff hX _).2 ⟨v, y', d, rfl, hm, hy'⟩

private theorem childrenPre_closed {E : List (Event α)} {p k : ℕ} {C X Y : Ldd α}
    (hC : C.WellFormed (k + 1)) (hY : ∀ z, z ∈ Y.denote ↔ ChildrenPreOf E p C X z) :
    ClosedPreBelow E p C.denote Y.denote := by
  intro e he hlt x hxC y hy hf
  obtain ⟨a, x', y', rfl, rfl, hf'⟩ := (fires_below hlt).1 hf
  obtain ⟨b, y'', d, heq, hm, hy''⟩ := (hY _).1 hy
  obtain ⟨rfl, rfl⟩ := List.cons.inj heq
  have hx' : x' ∈ (C.lookup a).denote := by
    rw [lookup_denote hC a]
    exact hxC
  exact (hY _).2 ⟨a, x', d, rfl, hm, ReachPre.step e he (by omega) hx' hf' hy''⟩

/-! ## Constrained backward saturation -/

/-- What saturating the children of a node against `C` with `B` gives. -/
private def SaturatesPreChildren (E : List (Event α)) (p k : ℕ) (C : Ldd α)
    (B : Ldd α → Ldd α) : Prop :=
  ∀ Y : Ldd α, Y.WellFormed (k + 1) →
    (B Y).WellFormed (k + 1) ∧ ∀ z, z ∈ (B Y).denote ↔ ChildrenPreOf E p C Y z

private theorem saturatePre_round {E : List (Event α)} {n p k : ℕ}
    (hE : ∀ e ∈ E, e.WellFormed n) (hk : n - p = k + 1) {C : Ldd α} (hC : C.WellFormed (n - p))
    {B : Ldd α → Ldd α} (hB : SaturatesPreChildren E p k C B) {X S : Ldd α}
    (hS : S.WellFormed (n - p)) (h2 : S.denote ⊆ PreSat E p C.denote X.denote)
    (hne : firePreTop E p C S ≠ S) :
    (B (firePreTop E p C S)).WellFormed (n - p) ∧ S.denote ⊂ (B (firePreTop E p C S)).denote ∧
      (B (firePreTop E p C S)).denote ⊆ PreSat E p C.denote X.denote ∧
      ClosedPreBelow E p C.denote (B (firePreTop E p C S)).denote := by
  obtain ⟨hT, hST, hbound, -⟩ := firePreTop_facts hE hC hS
  have hTX : (firePreTop E p C S).denote ⊆ PreSat E p C.denote X.denote :=
    hbound _ h2 preSat_closed
  have hTk : (firePreTop E p C S).WellFormed (k + 1) := hk ▸ hT
  have hCk : C.WellFormed (k + 1) := hk ▸ hC
  obtain ⟨hBw, hBd⟩ := hB _ hTk
  refine ⟨hk ▸ hBw, ?_, (childrenPre_sound hTk hCk hBd).trans (preSat_min hTX preSat_closed),
    childrenPre_closed hCk hBd⟩
  exact (ssubset_of_ne hS hT hST hne).trans_subset (childrenPre_superset hTk hBd)

private theorem saturatesPreChildren_of_ih {E : List (Event α)} {n p k : ℕ}
    (hk : n - p = k + 1) {C : Ldd α} (hCk : C.WellFormed (k + 1))
    (ih : ∀ (e d : Ldd α), d.WellFormed (n - (p + 1)) → e.WellFormed (n - (p + 1)) →
      (saturatePre E n (p + 1) e d).WellFormed (n - (p + 1)) ∧
        (saturatePre E n (p + 1) e d).denote = PreSat E (p + 1) e.denote d.denote) :
    SaturatesPreChildren E p k C
      (fun S => zipSpineLeft (fun d e => saturatePre E n (p + 1) e d) S C) := by
  intro Y hY
  have hdk : n - (p + 1) = k := by omega
  have hih : ∀ b d, (b, d) ∈ Y.spine →
      (saturatePre E n (p + 1) (C.lookup b) d).WellFormed k ∧
      (saturatePre E n (p + 1) (C.lookup b) d).denote =
        PreSat E (p + 1) (C.lookup b).denote d.denote := fun b d hm => by
    have := ih (C.lookup b) d (hdk ▸ (spine_wf hY hm).1) (hdk ▸ lookup_wf hCk)
    rwa [hdk] at this
  obtain ⟨hw, hd⟩ := zipSpineLeft_correct (fun d e => saturatePre E n (p + 1) e d)
    Y C hY hCk fun b d hm => (hih b d hm).1
  refine ⟨hw, fun z => (hd z).trans ⟨?_, ?_⟩⟩
  · rintro ⟨b, y, d, rfl, hm, hy⟩
    exact ⟨b, y, d, rfl, hm, (hih b d hm).2 ▸ hy⟩
  · rintro ⟨b, y, d, rfl, hm, hy⟩
    exact ⟨b, y, d, rfl, hm, (hih b d hm).2.symm ▸ hy⟩

private theorem saturatePre_correct (E : List (Event α)) {n : ℕ} (hE : ∀ e ∈ E, e.WellFormed n)
    (p : ℕ) (hp : p ≤ n) (C X : Ldd α) (hX : X.WellFormed (n - p)) (hC : C.WellFormed (n - p)) :
    (saturatePre E n p C X).WellFormed (n - p) ∧
      (saturatePre E n p C X).denote = PreSat E p C.denote X.denote := by
  unfold saturatePre
  split_ifs with h
  · obtain ⟨k, hk⟩ : ∃ k, n - p = k + 1 := ⟨n - p - 1, by omega⟩
    have hXk : X.WellFormed (k + 1) := hk ▸ hX
    have hCk : C.WellFormed (k + 1) := hk ▸ hC
    cases X with
    | zero => exact ⟨trivial, preSat_empty_right.symm⟩
    | one => exact absurd hXk (by simp [WellFormed])
    | node v d r =>
      cases C with
      | zero => exact ⟨hX, preSat_empty_left.symm⟩
      | one => exact absurd hCk (by simp [WellFormed])
      | node w e s =>
        dsimp only
        have hB := saturatesPreChildren_of_ih hk hCk fun e' d' hd' he' =>
          saturatePre_correct E hE (p + 1) (by omega) e' d' hd' he'
        obtain ⟨hB0w, hB0⟩ := hB (node v d r) hXk
        obtain ⟨⟨hw, h1, h2, hcb⟩, hfix⟩ := fixLoop_spec (firePreTop E p (node w e s))
          (fun S => zipSpineLeft (fun d' e' => saturatePre E n (p + 1) e' d') S (node w e s))
          (fun S => S.WellFormed (n - p) ∧ (node v d r).denote ⊆ S.denote ∧
            S.denote ⊆ PreSat E p (node w e s).denote (node v d r).denote ∧
            ClosedPreBelow E p (node w e s).denote S.denote)
          (fun S => (PreSat E p (node w e s).denote (node v d r).denote \ S.denote).ncard)
          (fun S ⟨hS, h1, h2, _⟩ hne => by
            obtain ⟨hw, hlt, hsat, hcb⟩ := saturatePre_round hE hk hC hB hS h2 hne
            exact ⟨⟨hw, h1.trans hlt.1, hsat, hcb⟩, missing_lt preSat_finite hlt hsat⟩)
          _ ⟨hk ▸ hB0w, childrenPre_superset hXk hB0, childrenPre_sound hXk hCk hB0,
            childrenPre_closed hCk hB0⟩
        exact ⟨hw, eq_preSat_of_closed h1 h2 (closedPre_of_fixed hE hC hw hcb (by rw [hfix]))⟩
  · exact ⟨hX, (preSat_end hE (by omega)).symm⟩
termination_by n - p
decreasing_by omega

private theorem saturatePre_terminates (E : List (Event α)) (n p : ℕ) (C X : Ldd α) :
    SaturatePreTerminates E n p C X := by
  intro hE hp _ hC S hS _ h2 hne
  obtain ⟨k, hk⟩ : ∃ k, n - p = k + 1 := ⟨n - p - 1, by omega⟩
  have hB := saturatesPreChildren_of_ih hk (hk ▸ hC) fun e d hd he =>
    saturatePre_correct E hE (p + 1) (by omega) e d hd he
  obtain ⟨-, hlt, hsat, -⟩ := saturatePre_round hE hk hC hB hS h2 hne
  exact ⟨hlt, hsat⟩

end Ldd

open Ldd

variable {α : Type*} [LinearOrder α]

theorem saturatePreCorrect (E : List (Event α)) (n p : ℕ) (C X : Ldd α) :
    SaturatePreCorrect E n p C X :=
  fun hE hp hX hC => saturatePre_correct E hE p hp C X hX hC

theorem saturatePreTerminates (E : List (Event α)) (n p : ℕ) (C X : Ldd α) :
    SaturatePreTerminates E n p C X :=
  saturatePre_terminates E n p C X

end MercLib.LDD
