module

public import MercLib.Theory.ParityGame.Layered

@[expose] public section

/-!
# Proofs: layered strategies and attractor layerings

Machine-generated; may be freely edited or regenerated (see AGENTS.md). The headline theorem is
stated in `Challenges/ParityGame.lean` (human-vetted).
-/

namespace MercLib.ParityGame

variable {V : Type*}

private theorem Game.attr_subset_local (G : Game V) (X : Set V) (α : Player) (U : Set V)
    (hU : U ⊆ X) : G.attr X α U ⊆ X := by
  rintro v ⟨k, hk⟩
  induction k generalizing v with
  | zero => exact hU hk
  | succ k ih =>
    simp only [Game.attrStage, Set.mem_union, Set.mem_ofPred_eq] at hk
    rcases hk with hk | ⟨hvX, -⟩
    · exact ih hk
    · exact hvX

private theorem eq_of_pairwise_disjoint_mem {ls : List (Set V)}
    (hdisj : ls.Pairwise Disjoint) {i j : ℕ} (hi : i < ls.length) (hj : j < ls.length)
    {v : V} (hvi : v ∈ ls[i]) (hvj : v ∈ ls[j]) : i = j := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact absurd hvj (Set.disjoint_left.mp (List.pairwise_iff_getElem.mp hdisj i j hi hj hij) hvi)
  · rfl
  · exact absurd hvi (Set.disjoint_left.mp (List.pairwise_iff_getElem.mp hdisj j i hj hi hji) hvj)

/-- **An attractor layering forces play into `U`.** -/
theorem Game.layeredAttractorForces (G : Game V) (X : Set V) (α : Player) (U : Set V)
    (ls : List (Set V)) : G.LayeredAttractorForces X α U ls := by
  intro _hX hU ⟨hne, h0, hdisj, hunion, hstep⟩
  have hsub : G.attr X α U ⊆ X := G.attr_subset_local X α U hU
  have hmem_attr : ∀ (i : ℕ) (hi : i < ls.length) {v : V}, v ∈ ls[i] → v ∈ G.attr X α U := by
    intro i hi v hv
    rw [← hunion]
    exact Set.mem_iUnion.mpr ⟨⟨i, hi⟩, hv⟩
  refine ⟨?_, ?_⟩
  · intro v hv hvU ho
    have hv' : v ∈ ⋃ i : Fin ls.length, ls[i] := hunion.symm ▸ hv
    obtain ⟨⟨i, hi⟩, hvi⟩ := Set.mem_iUnion.mp hv'
    have hi_pos : 0 < i := by
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · exact absurd (h0 ▸ hvi) hvU
      · exact hpos
    obtain ⟨j, hj, w, hwj, hedge⟩ := (hstep i hi hi_pos v hvi).1 ho
    refine ⟨w, hsub hv, hsub (hmem_attr j (Nat.lt_trans hj hi) hwj), ho, hedge,
      i, j, hi, hj, hvi, hwj⟩
  · intro σ hσ p hp hp0
    have hreach : ∀ i : ℕ, (hi : i < ls.length) → ∀ k : ℕ, p k ∈ ls[i] → ∃ n, p n ∈ U := by
      intro i
      induction i using Nat.strong_induction_on with
      | ind i ih =>
        intro hi k hpk
        rcases Nat.eq_zero_or_pos i with rfl | hi_pos
        · exact ⟨k, h0 ▸ hpk⟩
        · obtain ⟨_, hnextX, hedge, hconf⟩ := hp k
          by_cases ho : G.owner (p k) = α
          · have hpk_notU : p k ∉ U := by
              intro hpkU
              have hEq := eq_of_pairwise_disjoint_mem hdisj (List.length_pos_of_ne_nil hne) hi
                (h0.symm ▸ hpkU) hpk
              omega
            obtain ⟨_, _, _, _, i', j, hi', hj, hpk_i', hσ_j⟩ :=
              hσ (p k) (hmem_attr i hi hpk) hpk_notU ho
            have hi_eq : i' = i := eq_of_pairwise_disjoint_mem hdisj hi' hi hpk_i' hpk
            subst hi_eq
            exact ih j hj (Nat.lt_trans hj hi) (k + 1) (hconf ho ▸ hσ_j)
          · obtain ⟨j, hj, hnext_j⟩ := (hstep i hi hi_pos (p k) hpk).2 ho (p (k + 1)) hnextX hedge
            exact ih j hj (Nat.lt_trans hj hi) (k + 1) hnext_j
    have hp0' : p 0 ∈ ⋃ i : Fin ls.length, ls[i] := hunion.symm ▸ hp0
    obtain ⟨⟨i, hi⟩, hpi⟩ := Set.mem_iUnion.mp hp0'
    exact hreach i hi 0 hpi

end MercLib.ParityGame
