import MercLib.Algorithms.Sigref.Proofs.Strong_Proofs
import MercLib.Algorithms.Sigref.Proofs.Branching_Proofs

/-!
# Tests for `strongSigref` and `branchingSigref`

The loops make classical choices, so they cannot be run. Instead, their correctness statements are
applied to the LTS `0 -τ→ 1 -a→ 2`. It satisfies the hypotheses, which shows that they can hold
together, and the results are not trivial: branching refinement keeps `0` and `1` together and
separates `1` from `2`, and strong refinement separates `0` from `1`.
-/

namespace MercLibTest.Sigref

open Cslib MercLib.LTS MercLib.Signatures MercLib.Sigref

/-- The labels `τ` (`false`) and `a` (`true`). -/
instance : HasTau Bool := ⟨false⟩

/-- `0 -τ→ 1 -a→ 2`. -/
def lts : LTS (Fin 3) Bool where
  Tr s μ t := (s = 0 ∧ μ = false ∧ t = 1) ∨ (s = 1 ∧ μ = true ∧ t = 2)

/-- The example satisfies the hypothesis of `BranchingSigrefRunCorrect`. -/
theorem lts_tauLoopFree : TauLoopFree lts := by
  refine Subrelation.wf (r := fun s' s : Fin 3 => s'.rev < s.rev) ?_
    (InvImage.wf Fin.rev wellFounded_lt)
  rintro s' s (⟨rfl, -, rfl⟩ | ⟨-, h, -⟩)
  · decide
  · exact absurd h (by decide)

/-- `0` and `1` are branching bisimilar: the τ-step is inert. -/
example : (branchingSigref lts).r 0 1 := by
  refine (branchingSigrefRunCorrect lts lts_tauLoopFree 0 1).2 ?_
  have h01 : lts.Tr 0 HasTau.τ 1 := .inl ⟨rfl, rfl, rfl⟩
  have h12 : lts.Tr 1 true 2 := .inr ⟨rfl, rfl, rfl⟩
  refine ⟨fun s t => s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0), .inr (.inl ⟨rfl, rfl⟩), ?_⟩
  rintro s t (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) μ
  · exact ⟨fun s' h => .inr ⟨s, s', .refl, h, .inl rfl, .inl rfl⟩,
      fun s' h => .inr ⟨s, s', .refl, h, .inl rfl, .inl rfl⟩⟩
  · constructor
    · rintro s' (⟨-, rfl, rfl⟩ | ⟨h, -⟩)
      · exact .inl ⟨rfl, .inl rfl⟩
      · exact absurd h (by decide)
    · rintro t' (⟨h, -⟩ | ⟨-, rfl, rfl⟩)
      · exact absurd h (by decide)
      · exact .inr ⟨1, 2, .single h01, h12, .inl rfl, .inl rfl⟩
  · constructor
    · rintro s' (⟨h, -⟩ | ⟨-, rfl, rfl⟩)
      · exact absurd h (by decide)
      · exact .inr ⟨1, 2, .single h01, h12, .inl rfl, .inl rfl⟩
    · rintro t' (⟨-, rfl, rfl⟩ | ⟨h, -⟩)
      · exact .inl ⟨rfl, .inl rfl⟩
      · exact absurd h (by decide)

/-- `1` can do an `a`-step and `2` cannot. -/
example : ¬ (branchingSigref lts).r 1 2 := by
  intro h
  obtain ⟨r, hr, hb⟩ := (branchingSigrefRunCorrect lts lts_tauLoopFree 1 2).1 h
  rcases (hb hr true).1 2 (.inr ⟨rfl, rfl, rfl⟩) with ⟨h, -⟩ | ⟨t, t', hs, ht, -⟩
  · exact absurd h (by decide)
  · -- `2` has no transitions, so it only reaches itself silently
    have h2 : t = 2 := by
      rcases Relation.ReflTransGen.cases_head ((LTS.sTr_τSTr_iff lts).1 hs) with h | ⟨u, hu, -⟩
      · exact h.symm
      · rcases hu with ⟨h, -⟩ | ⟨h, -⟩ <;> exact absurd h (by decide)
    subst h2
    rcases ht with ⟨h, -⟩ | ⟨h, -⟩ <;> exact absurd h (by decide)

/-- `0` can do a `τ`-step and `1` cannot, so they are not strongly bisimilar. -/
example : ¬ (strongSigref lts).r 0 1 := by
  intro h
  obtain ⟨r, hr, hb⟩ := (strongSigrefRunCorrect lts 0 1).1 h
  have h01 : lts.Tr 0 false 1 := .inl ⟨rfl, rfl, rfl⟩
  obtain ⟨t, ht, -⟩ := hb.follow_fst hr h01
  rcases ht with ⟨h, -⟩ | ⟨-, h, -⟩ <;> exact absurd h (by decide)

end MercLibTest.Sigref
