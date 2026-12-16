module

public import MercLib.Algorithms.ParityGame.LayerTree

@[expose] public section

/-!
# Proofs: balanced layer tree for querying a layered strategy

Machine-generated; may be freely edited or regenerated (see AGENTS.md). The headline theorem is
stated in `Challenges/ParityGame.lean` (human-vetted).
-/

namespace MercLib.ParityGame

variable {V S : Type*}

private theorem isEmpty_iff (G : Game V) (O : SetOps S) (M : SetModel V G O)
    {a : S} (ha : M.Valid a) : O.isEmpty a = true ↔ M.denote a = ∅ := by
  unfold SetOps.isEmpty
  let _ : DecidableEq S := O.decEq
  rw [decide_eq_true_iff, M.ext a O.empty ha M.empty_valid, M.empty_denote]

private theorem build_spec (G : Game V) (O : SetOps S) (M : SetModel V G O)
    (owned : S) (howned : M.Valid owned)
    (layers : List S) (hne : layers ≠ []) (hlayers : ∀ L ∈ layers, M.Valid L)
    (offset : ℕ) :
    let t := LayerTree.build O owned layers offset
    M.Valid t.targets ∧ M.Valid t.sources ∧
      (∀ y, y ∈ M.denote t.targets ↔ ∃ (j : ℕ) (hj : j < layers.length), y ∈ M.denote layers[j]) ∧
      (∀ x, x ∈ M.denote t.sources ↔
        x ∈ M.denote owned ∧
        ∃ (i : ℕ) (hi : i < layers.length), 0 < offset + i ∧ x ∈ M.denote layers[i]) := by
  rw [LayerTree.build]
  by_cases hlen : layers.length ≤ 1
  · simp only [hlen, ↓reduceDIte]
    rcases layers with _ | ⟨L, _ | ⟨_, _⟩⟩
    · exact absurd rfl hne
    · have hL : M.Valid L := hlayers L (by simp)
      refine ⟨hL, ?_, ?_, ?_⟩
      · simp only [LayerTree.sources, List.headD_cons, beq_iff_eq]
        split_ifs
        · exact M.empty_valid
        · exact M.inter_valid L owned hL howned
      · intro y
        simp only [LayerTree.targets, List.headD_cons, List.length_singleton]
        constructor
        · intro hy
          exact ⟨0, Nat.zero_lt_one, hy⟩
        · rintro ⟨j, hj, hy⟩
          have hj0 : j = 0 := by omega
          subst hj0
          exact hy
      · intro x
        simp only [LayerTree.sources, List.headD_cons, List.length_singleton, beq_iff_eq]
        split_ifs with h0
        · subst h0
          rw [M.empty_denote]
          simp only [Set.mem_empty_iff_false, false_iff, not_and, not_exists]
          intro _ i hi hpos
          omega
        · rw [M.inter_denote L owned hL howned, Set.mem_inter_iff]
          constructor
          · rintro ⟨hxL, hxo⟩
            exact ⟨hxo, 0, Nat.zero_lt_one, by omega, hxL⟩
          · rintro ⟨hxo, i, hi, _, hxi⟩
            have hi0 : i = 0 := by omega
            subst hi0
            exact ⟨hxi, hxo⟩
    · simp at hlen
  · simp only [hlen, ↓reduceDIte]
    set mid := layers.length / 2
    have hmid_pos : 0 < mid := by omega
    have hmid_lt : mid < layers.length := by omega
    have htake_len : (layers.take mid).length = mid := by simp [List.length_take]; omega
    have hdrop_len : (layers.drop mid).length = layers.length - mid := by simp [List.length_drop]
    have htake_lt : (layers.take mid).length < layers.length := by omega
    have hdrop_lt : (layers.drop mid).length < layers.length := by omega
    have htake_ne : layers.take mid ≠ [] := by intro h; simp [h] at htake_len; omega
    have hdrop_ne : layers.drop mid ≠ [] := by intro h; simp [h] at hdrop_len; omega
    have htake_valid : ∀ L ∈ layers.take mid, M.Valid L :=
      fun L hL => hlayers L (List.mem_of_mem_take hL)
    have hdrop_valid : ∀ L ∈ layers.drop mid, M.Valid L :=
      fun L hL => hlayers L (List.mem_of_mem_drop hL)
    have hl := build_spec G O M owned howned (layers.take mid) htake_ne htake_valid offset
    have hr := build_spec G O M owned howned (layers.drop mid) hdrop_ne hdrop_valid (offset + mid)
    rcases hl with ⟨hlt_v, hls_v, hlt_m, hls_m⟩
    rcases hr with ⟨hrt_v, hrs_v, hrt_m, hrs_m⟩
    set left := LayerTree.build O owned (layers.take mid) offset
    set right := LayerTree.build O owned (layers.drop mid) (offset + mid)
    refine ⟨M.union_valid _ _ hlt_v hrt_v, M.union_valid _ _ hls_v hrs_v, ?_, ?_⟩
    · intro y
      change y ∈ M.denote (O.union left.targets right.targets) ↔ _
      rw [M.union_denote _ _ hlt_v hrt_v, Set.mem_union, hlt_m, hrt_m]
      constructor
      · rintro (⟨j, hj, hy⟩ | ⟨j, hj, hy⟩)
        · refine ⟨j, by omega, ?_⟩
          simpa [List.getElem_take] using hy
        · refine ⟨mid + j, by omega, ?_⟩
          simpa [List.getElem_drop] using hy
      · rintro ⟨j, hj, hy⟩
        by_cases hjm : j < mid
        · left
          refine ⟨j, by omega, ?_⟩
          simpa [List.getElem_take] using hy
        · right
          refine ⟨j - mid, by omega, ?_⟩
          have hidx : mid + (j - mid) = j := by omega
          simpa [List.getElem_drop, hidx] using hy
    · intro x
      change x ∈ M.denote (O.union left.sources right.sources) ↔ _
      rw [M.union_denote _ _ hls_v hrs_v, Set.mem_union, hls_m, hrs_m]
      constructor
      · rintro (⟨hxo, i, hi, hpos, hx⟩ | ⟨hxo, i, hi, hpos, hx⟩)
        · refine ⟨hxo, i, by omega, hpos, ?_⟩
          simpa [List.getElem_take] using hx
        · refine ⟨hxo, mid + i, by omega, by omega, ?_⟩
          simpa [List.getElem_drop] using hx
      · rintro ⟨hxo, i, hi, hpos, hx⟩
        by_cases him : i < mid
        · left
          refine ⟨hxo, i, by omega, hpos, ?_⟩
          simpa [List.getElem_take] using hx
        · right
          refine ⟨hxo, i - mid, by omega, by omega, ?_⟩
          have hidx : mid + (i - mid) = i := by omega
          simpa [List.getElem_drop, hidx] using hx
termination_by layers.length

private theorem visit_spec (G : Game V) (O : SetOps S) (M : SetModel V G O)
    (owned : S) (howned : M.Valid owned)
    (layers : List S) (hne : layers ≠ []) (hlayers : ∀ L ∈ layers, M.Valid L)
    (offset : ℕ) (u : S) (hu : M.Valid u) (v : Option S) (hv : ∀ v₀, v = some v₀ → M.Valid v₀) :
    let pairs := LayerTree.visit O (LayerTree.build O owned layers offset) u v
    (∀ p ∈ pairs, M.Valid p.1 ∧ M.Valid p.2) ∧
    ∀ x y : V,
      (∃ p ∈ pairs, x ∈ M.denote p.1 ∧ y ∈ M.denote p.2) ↔
        x ∈ M.denote u ∧ (∀ v₀, v = some v₀ → y ∈ M.denote v₀) ∧ x ∈ M.denote owned ∧
          ∃ (i j : ℕ) (hi : i < layers.length) (hj : j < i),
            0 < offset + i ∧ x ∈ M.denote layers[i] ∧
            y ∈ M.denote (layers[j]'(Nat.lt_trans hj hi)) := by
  have hbuild := build_spec G O M owned howned layers hne hlayers offset
  by_cases hlen : layers.length ≤ 1
  · rw [LayerTree.build]
    simp only [hlen, ↓reduceDIte, LayerTree.visit, List.not_mem_nil, false_implies, implies_true,
      false_and, exists_false, false_iff, true_and, not_and, not_exists]
    intro x y _ _ _ i j hi hj
    omega
  · set mid := layers.length / 2
    have hmid_pos : 0 < mid := by omega
    have hmid_lt : mid < layers.length := by omega
    have htake_len : (layers.take mid).length = mid := by simp [List.length_take]; omega
    have hdrop_len : (layers.drop mid).length = layers.length - mid := by simp [List.length_drop]
    have htake_lt : (layers.take mid).length < layers.length := by omega
    have hdrop_lt : (layers.drop mid).length < layers.length := by omega
    have htake_ne : layers.take mid ≠ [] := by intro h; simp [h] at htake_len; omega
    have hdrop_ne : layers.drop mid ≠ [] := by intro h; simp [h] at hdrop_len; omega
    have htake_valid : ∀ L ∈ layers.take mid, M.Valid L :=
      fun L hL => hlayers L (List.mem_of_mem_take hL)
    have hdrop_valid : ∀ L ∈ layers.drop mid, M.Valid L :=
      fun L hL => hlayers L (List.mem_of_mem_drop hL)
    set left := LayerTree.build O owned (layers.take mid) offset
    set right := LayerTree.build O owned (layers.drop mid) (offset + mid)
    set t := O.union left.targets right.targets
    set s := O.union left.sources right.sources
    have hnode_eq : LayerTree.build O owned layers offset = LayerTree.node t s left right := by
      rw [LayerTree.build]
      simp only [hlen, ↓reduceDIte]
      rfl
    rw [hnode_eq] at hbuild ⊢
    rcases hbuild with ⟨ht_v, hs_v, ht_m, hs_m⟩
    simp only [LayerTree.targets, LayerTree.sources] at ht_v hs_v ht_m hs_m
    simp only [LayerTree.visit]
    by_cases h1 : O.isEmpty (O.inter u s) = true
    · simp only [h1, ↓reduceIte]
      refine ⟨by simp, fun x y => ?_⟩
      simp only [List.not_mem_nil, false_and, exists_false, false_iff, not_and, not_exists]
      intro hxu _ hxo i j hi _ hpos hxi _
      have hxs : x ∈ M.denote s := (hs_m x).2 ⟨hxo, i, hi, hpos, hxi⟩
      have hus_empty : M.denote (O.inter u s) = ∅ :=
        (isEmpty_iff G O M (M.inter_valid u s hu hs_v)).1 h1
      have hx_inter : x ∈ M.denote (O.inter u s) := by
        rw [M.inter_denote u s hu hs_v]
        exact ⟨hxu, hxs⟩
      rw [hus_empty] at hx_inter
      exact hx_inter
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      have hmain :
          let srcs := O.inter u right.sources
          let tgts := match (generalizing := false) v with
            | some v₀ => O.inter v₀ left.targets | none => left.targets
          let here :=
            if O.isEmpty srcs then ([] : List (S × S))
            else if O.isEmpty tgts then [] else [(srcs, tgts)]
          let pairs := here ++ LayerTree.visit O left u v ++ LayerTree.visit O right u v
          (∀ p ∈ pairs, M.Valid p.1 ∧ M.Valid p.2) ∧
          ∀ x y : V,
            (∃ p ∈ pairs, x ∈ M.denote p.1 ∧ y ∈ M.denote p.2) ↔
              x ∈ M.denote u ∧ (∀ v₀, v = some v₀ → y ∈ M.denote v₀) ∧ x ∈ M.denote owned ∧
                ∃ (i j : ℕ) (hi : i < layers.length) (hj : j < i),
                  0 < offset + i ∧ x ∈ M.denote layers[i] ∧
                  y ∈ M.denote (layers[j]'(Nat.lt_trans hj hi)) := by
        have hl_build := build_spec G O M owned howned (layers.take mid) htake_ne htake_valid offset
        have hr_build := build_spec G O M owned howned (layers.drop mid) hdrop_ne hdrop_valid (offset + mid)
        rcases hl_build with ⟨hlt_v, _, hlt_m, _⟩
        rcases hr_build with ⟨_, hrs_v, _, hrs_m⟩
        have hl_visit := visit_spec G O M owned howned (layers.take mid) htake_ne htake_valid offset u hu v hv
        have hr_visit := visit_spec G O M owned howned (layers.drop mid) hdrop_ne hdrop_valid (offset + mid) u hu v hv
        rcases hl_visit with ⟨hl_vp, hl_mp⟩
        rcases hr_visit with ⟨hr_vp, hr_mp⟩
        set srcs := O.inter u right.sources
        set tgts := match v with | some v₀ => O.inter v₀ left.targets | none => left.targets
        set here :=
          if O.isEmpty srcs then ([] : List (S × S))
          else if O.isEmpty tgts then [] else [(srcs, tgts)]
        have hsrcs_v : M.Valid srcs := M.inter_valid u right.sources hu hrs_v
        have htgts_v : M.Valid tgts := by
          cases v with
          | none => exact hlt_v
          | some v₀ => exact M.inter_valid v₀ left.targets (hv v₀ rfl) hlt_v
        have hsrcs_m : ∀ x, x ∈ M.denote srcs ↔ x ∈ M.denote u ∧ x ∈ M.denote right.sources := by
          intro x
          rw [M.inter_denote u right.sources hu hrs_v, Set.mem_inter_iff]
        have htgts_m : ∀ y, y ∈ M.denote tgts ↔
            (∀ v₀, v = some v₀ → y ∈ M.denote v₀) ∧ y ∈ M.denote left.targets := by
          intro y
          cases v with
          | none => simp [tgts]
          | some v₀ =>
            simp only [tgts, Option.some.injEq, forall_eq']
            rw [M.inter_denote v₀ left.targets (hv v₀ rfl) hlt_v, Set.mem_inter_iff]
        have hhere_v : ∀ p ∈ here, M.Valid p.1 ∧ M.Valid p.2 := by
          intro p hp
          dsimp only [here] at hp
          split_ifs at hp
          · simp at hp
          · simp at hp
          · simp only [List.mem_singleton] at hp
            subst hp
            exact ⟨hsrcs_v, htgts_v⟩
        have hhere_m : ∀ x y, (∃ p ∈ here, x ∈ M.denote p.1 ∧ y ∈ M.denote p.2) ↔
            x ∈ M.denote srcs ∧ y ∈ M.denote tgts := by
          intro x y
          dsimp only [here]
          split_ifs with hs ht
          · simp only [List.not_mem_nil, false_and, exists_false, false_iff, not_and]
            intro hx _
            have hse := (isEmpty_iff G O M hsrcs_v).1 hs
            rw [hse] at hx
            exact hx
          · simp only [List.not_mem_nil, false_and, exists_false, false_iff, not_and]
            intro _ hy
            have hte := (isEmpty_iff G O M htgts_v).1 ht
            rw [hte] at hy
            exact hy
          · simp
        constructor
        · intro p hp
          simp only [List.mem_append] at hp
          rcases hp with (hp | hp) | hp
          · exact hhere_v p hp
          · exact hl_vp p hp
          · exact hr_vp p hp
        · intro x y
          have hsplit :
              (∃ p ∈ here ++ LayerTree.visit O left u v ++ LayerTree.visit O right u v,
                x ∈ M.denote p.1 ∧ y ∈ M.denote p.2) ↔
              (∃ p ∈ here, x ∈ M.denote p.1 ∧ y ∈ M.denote p.2) ∨
              (∃ p ∈ LayerTree.visit O left u v, x ∈ M.denote p.1 ∧ y ∈ M.denote p.2) ∨
              (∃ p ∈ LayerTree.visit O right u v, x ∈ M.denote p.1 ∧ y ∈ M.denote p.2) := by
            simp only [List.mem_append]
            grind
          rw [hsplit, hhere_m, hl_mp, hr_mp, hsrcs_m, htgts_m, hrs_m, hlt_m]
          constructor
          · rintro (⟨⟨hxu, hxo, i, hi, hpos, hxi⟩, hyv, j, hj, hyj⟩ |
              ⟨hxu, hyv, hxo, i, j, hi, hj, hpos, hxi, hyj⟩ |
              ⟨hxu, hyv, hxo, i, j, hi, hj, hpos, hxi, hyj⟩)
            · refine ⟨hxu, hyv, hxo, mid + i, j, by omega, by omega, by omega, ?_, ?_⟩
              · simpa [List.getElem_drop] using hxi
              · simpa [List.getElem_take] using hyj
            · refine ⟨hxu, hyv, hxo, i, j, by omega, hj, hpos, ?_, ?_⟩
              · simpa [List.getElem_take] using hxi
              · simpa [List.getElem_take] using hyj
            · refine ⟨hxu, hyv, hxo, mid + i, mid + j, by omega, by omega, by omega, ?_, ?_⟩
              · simpa [List.getElem_drop] using hxi
              · simpa [List.getElem_drop] using hyj
          · rintro ⟨hxu, hyv, hxo, i, j, hi, hj, hpos, hxi, hyj⟩
            by_cases him : i < mid
            · right; left
              refine ⟨hxu, hyv, hxo, i, j, by omega, hj, hpos, ?_, ?_⟩
              · simpa [List.getElem_take] using hxi
              · simpa [List.getElem_take] using hyj
            · by_cases hjm : j < mid
              · left
                have hidx : mid + (i - mid) = i := by omega
                refine ⟨⟨hxu, hxo, i - mid, by omega, by omega, ?_⟩, hyv, j, by omega, ?_⟩
                · simpa [List.getElem_drop, hidx] using hxi
                · simpa [List.getElem_take] using hyj
              · right; right
                have hidxi : mid + (i - mid) = i := by omega
                have hidxj : mid + (j - mid) = j := by omega
                refine ⟨hxu, hyv, hxo, i - mid, j - mid, by omega, by omega, by omega, ?_, ?_⟩
                · simpa [List.getElem_drop, hidxi] using hxi
                · simpa [List.getElem_drop, hidxj] using hyj
      cases v with
      | none =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact hmain
      | some v₀ =>
        by_cases h2 : O.isEmpty (O.inter v₀ t) = true
        · simp only [h2, ↓reduceIte]
          refine ⟨by simp, fun x y => ?_⟩
          simp only [List.not_mem_nil, false_and, exists_false, false_iff, not_and, not_exists]
          intro _ hyv _ i j hi hj _ _ hyj
          have hyv₀ : y ∈ M.denote v₀ := hyv v₀ rfl
          have hyt : y ∈ M.denote t := (ht_m y).2 ⟨j, Nat.lt_trans hj hi, hyj⟩
          have hvt_empty : M.denote (O.inter v₀ t) = ∅ :=
            (isEmpty_iff G O M (M.inter_valid v₀ t (hv v₀ rfl) ht_v)).1 h2
          have hy_inter : y ∈ M.denote (O.inter v₀ t) := by
            rw [M.inter_denote v₀ t (hv v₀ rfl) ht_v]
            exact ⟨hyv₀, hyt⟩
          rw [hvt_empty] at hy_inter
          exact hy_inter
        · simp only [h2, Bool.false_eq_true, ↓reduceIte]
          exact hmain
termination_by layers.length

theorem layerTreeMovesCorrect (G : Game V) (O : SetOps S) (M : SetModel V G O)
    (owned : S) (piece : List S) (u : S) (v : Option S) :
    LayerTreeMovesCorrect G O M owned piece u v := by
  intro howned hne hpiece hu hv
  have h := visit_spec G O M owned howned piece hne hpiece 0 u hu v hv
  refine ⟨h.1, fun x y => (h.2 x y).trans ?_⟩
  constructor
  · rintro ⟨hxu, hyv, hxo, i, j, hi, hj, _, hxi, hyj⟩
    exact ⟨hxu, hyv, hxo, i, j, hi, hj, hxi, hyj⟩
  · rintro ⟨hxu, hyv, hxo, i, j, hi, hj, hxi, hyj⟩
    exact ⟨hxu, hyv, hxo, i, j, hi, hj, by omega, hxi, hyj⟩

end MercLib.ParityGame
