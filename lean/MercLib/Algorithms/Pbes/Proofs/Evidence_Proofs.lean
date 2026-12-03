module

public import MercLib.Algorithms.Pbes.Evidence
import MercLib.Theory.Pbes.Proofs.Evidence_Proofs

@[expose] public section

/-!
# Proofs: two-phase evidence generation

Machine-generated; may be freely edited or regenerated (see AGENTS.md). The headline theorems are
stated in `Challenges/Pbes.lean` (human-vetted).
-/

namespace MercLib.Evidence

variable {A : Type*}

/-! ## The dual equation system -/

private theorem infOften_succ (s : ℕ → ℕ) (m : ℕ) :
    InfOften (fun k => s k + 1) (m + 1) ↔ InfOften s m := by
  simp [InfOften]

private theorem not_infOften_succ_zero (s : ℕ → ℕ) : ¬ InfOften (fun k => s k + 1) 0 := by
  intro h
  obtain ⟨k, -, hk⟩ := h 0
  simp at hk

private theorem minInf_succ (s : ℕ → ℕ) (n : ℕ) :
    MinInf (fun k => s k + 1) n ↔ ∃ m, n = m + 1 ∧ MinInf s m := by
  constructor
  · rintro ⟨hn, hmin⟩
    obtain _ | m := n
    · exact (not_infOften_succ_zero s hn).elim
    refine ⟨m, rfl, (infOften_succ s m).1 hn, fun m' hm' => ?_⟩
    have := hmin (m' + 1) ((infOften_succ s m').2 hm')
    omega
  · rintro ⟨m, rfl, hm, hmin⟩
    refine ⟨(infOften_succ s m).2 hm, fun x hx => ?_⟩
    obtain _ | x := x
    · exact (not_infOften_succ_zero s hx).elim
    have := hmin x ((infOften_succ s x).1 hx)
    omega

private theorem exists_minInf_succ (s : ℕ → ℕ) (r : ℕ) (hr : r < 2) :
    (∃ n, MinInf (fun k => s k + 1) n ∧ n % 2 = r) ↔ ∃ m, MinInf s m ∧ m % 2 = 1 - r := by
  constructor
  · rintro ⟨n, hn, hpar⟩
    obtain ⟨m, rfl, hm⟩ := (minInf_succ s n).1 hn
    exact ⟨m, hm, by omega⟩
  · rintro ⟨m, hm, hpar⟩
    exact ⟨m + 1, (minInf_succ s _).2 ⟨m, rfl, hm⟩, by omega⟩

/-- The proof graphs of the dual are the refutation graphs. -/
private theorem proof_dual (B : Bes A) (G : Graph A) :
    IsProofGraph B.dual G ↔ IsRefutationGraph B G := by
  unfold IsProofGraph IsRefutationGraph
  refine and_congr Iff.rfl (forall_congr' fun p => imp_congr_right fun _ => ?_)
  exact exists_minInf_succ (fun k => B.rank (p k)) 0 (by omega)

/-- The refutation graphs of the dual are the proof graphs. -/
private theorem refutation_dual (B : Bes A) (G : Graph A) :
    IsRefutationGraph B.dual G ↔ IsProofGraph B G := by
  unfold IsProofGraph IsRefutationGraph
  refine and_congr (by simp only [Bes.dual, not_not])
    (forall_congr' fun p => imp_congr_right fun _ => ?_)
  exact exists_minInf_succ (fun k => B.rank (p k)) 1 (by omega)

private theorem encoded_dual (B : Bes A) (hB : B.Encoded) : B.dual.Encoded := by
  constructor
  · intro a η h
    have hk : B.kind a = .neg := by
      simp only [Bes.dual] at h
      revert h
      cases B.kind a <;> simp [Kind.swap]
    exact hB.2 a _ hk
  · intro a η h hr
    have hk : B.kind a = .pos := by
      simp only [Bes.dual] at h
      revert h
      cases B.kind a <;> simp [Kind.swap]
    exact hr (hB.1 a _ hk)

private theorem isProofGraph_congr {B B' : Bes A} (hr : ∀ a η, B.rhs a η ↔ B'.rhs a η)
    (hk : ∀ a, B.rank a = B'.rank a) (G : Graph A) : IsProofGraph B G ↔ IsProofGraph B' G := by
  unfold IsProofGraph
  simp only [hr, hk]

/-- The core of the dual is the dual of the core. -/
private theorem core_dual (B : Bes A) (G : Graph A) :
    IsProofGraph B.dual.core G ↔ IsProofGraph B.core.dual G := by
  refine isProofGraph_congr (B := B.dual.core) (B' := B.core.dual) (fun a η => ?_) (fun _ => rfl) G
  show (¬ B.rhs a _) ↔ (¬ B.rhs a _)
  apply not_congr
  apply Eq.to_iff
  congr 1
  funext b
  unfold Bes.coreEnv
  simp only [Bes.dual]
  cases B.kind b <;> simp [Kind.swap]

/-! ## The algorithm -/

theorem solveWithEvidenceCorrect (S : Solver A) (B : Bes A) (a : A) :
    SolveWithEvidenceCorrect S B a := by
  intro hS hB r hr
  unfold solveWithEvidence at hr
  cases e1 : S B.core a with
  | proof G =>
    simp only [e1] at hr
    have h2 := hS (guided B.trueE G) a
    cases e2 : S (guided B.trueE G) a with
    | proof G' =>
      rw [e2] at h2
      simp only [e2, Option.pure_def, Option.some.injEq] at hr
      subst hr
      exact ⟨h2.2, fun _ => guidedSound B G G' h2.1, fun h => by simp at h⟩
    | refutation _ =>
      simp [e2] at hr
  | refutation G =>
    simp only [e1] at hr
    have h2 := hS (guided B.dual.trueE G).dual a
    cases e2 : S (guided B.dual.trueE G).dual a with
    | refutation G' =>
      rw [e2] at h2
      simp only [e2, Option.pure_def, Option.some.injEq] at hr
      subst hr
      have hP : IsProofGraph (guided B.dual.trueE G) G' := (refutation_dual _ G').1 h2.1
      exact ⟨h2.2, fun h => by simp at h,
        fun _ => (proof_dual B G').1 (guidedSound B.dual G G' hP)⟩
    | proof _ =>
      simp [e2] at hr

theorem solveWithEvidenceSucceeds (S : Solver A) (B : Bes A) (a : A) :
    SolveWithEvidenceSucceeds S B a := by
  intro hS hB ha
  unfold solveWithEvidence
  have h1 := hS B.core a
  cases e1 : S B.core a with
  | proof G =>
    rw [e1] at h1
    have h2 := hS (guided B.trueE G) a
    cases e2 : S (guided B.trueE G) a with
    | proof G' => simp [e2]
    | refutation R =>
      rw [e2] at h2
      obtain ⟨G', hG', hmem, -⟩ := guidedExtends B hB G h1.1
      exact (consistent _ G' R a hG' h2.1 (hmem a h1.2 ha) h2.2).elim
  | refutation G =>
    rw [e1] at h1
    have hG : IsProofGraph B.dual.core G := (core_dual B G).2 ((proof_dual B.core G).2 h1.1)
    have h2 := hS (guided B.dual.trueE G).dual a
    cases e2 : S (guided B.dual.trueE G).dual a with
    | refutation G' => simp [e2]
    | proof P =>
      rw [e2] at h2
      have hP : IsRefutationGraph (guided B.dual.trueE G) P := (proof_dual _ P).1 h2.1
      have hka : B.dual.kind a = .core := by
        show (B.kind a).swap = .core
        rw [ha]
        rfl
      obtain ⟨G', hG', hmem, -⟩ := guidedExtends B.dual (encoded_dual B hB) G hG
      exact (consistent _ G' P a hG' hP (hmem a h1.2 hka) h2.2).elim

end MercLib.Evidence
