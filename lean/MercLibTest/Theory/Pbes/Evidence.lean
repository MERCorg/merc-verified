import MercLib.Theory.Pbes.Basic
import MercLib.Algorithms.Pbes.Basic

/-!
# Tests for `MercLib.Theory.Pbes.Evidence` and `MercLib.Algorithms.Pbes.Evidence`

Non-vacuity of the hypotheses of the evidence-generation statements: an encoded equation system
with an evidence variable that holds, and a correct solver for every equation system over one
instantiation, so that `SolverCorrect` is satisfiable and `solveWithEvidence` returns evidence.
-/

namespace MercLibTest.Evidence

open MercLib.Evidence

/-! ## An encoded equation system with a witness -/

/-- `νX = Z⁺` with `νZ⁺ = true`: instantiation `0` is `X`, instantiation `1` is `Z⁺`. -/
def withWitness : Bes (Fin 2) where
  kind a := if a = 0 then .core else .pos
  rhs a η := if a = 0 then η 1 else True
  rank _ := 0
  mono a η η' h hη := by
    by_cases ha : a = 0
    · simp only [ha, ite_true] at hη ⊢
      exact h 1 hη
    · simp only [ha, ite_false] at hη ⊢

example : withWitness.Encoded := by
  refine ⟨fun a _ h => ?_, fun a _ h => ?_⟩
  · by_cases ha : a = 0 <;> simp_all [withWitness]
  · by_cases ha : a = 0 <;> simp_all [withWitness]

/-- The proof graph `X → Z⁺`. -/
def witnessGraph : Graph (Fin 2) where
  V := Set.univ
  E a b := a = 0 ∧ b = 1
  edge_mem _ _ _ := ⟨trivial, trivial⟩

example : Holds withWitness 0 := by
  refine ⟨witnessGraph, ⟨fun a _ => ?_, fun p hp => ?_⟩, trivial⟩
  · by_cases ha : a = 0 <;> simp [withWitness, witnessGraph, ha]
  · -- `Z⁺` has no successor, so there is no infinite path.
    obtain ⟨-, h1⟩ := hp 0
    obtain ⟨h0, -⟩ := hp 1
    rw [h1] at h0
    exact absurd h0 (by decide)

/-! ## A correct solver over one instantiation -/

/-- The graph with the single vertex `()` and a self-loop if `loop` holds. -/
def single (loop : Prop) : Graph Unit where
  V := Set.univ
  E _ _ := loop
  edge_mem _ _ _ := ⟨trivial, trivial⟩

/-- Every path over `Unit` stays at `()`, whose rank occurs infinitely often. -/
theorem single_minInf (B : Bes Unit) (p : ℕ → Unit) :
    MinInf (fun k => B.rank (p k)) (B.rank ()) := by
  refine ⟨fun N => ⟨N, le_refl N, rfl⟩, fun m hm => ?_⟩
  obtain ⟨k, -, hk⟩ := hm 0
  exact le_of_eq hk

open Classical in
/-- Solves an equation system over one instantiation `X`: `X` holds without dependencies if its
right-hand side holds when `X` is false; otherwise it holds with a self-loop if the right-hand side
holds when `X` is true and the rank is even; otherwise it is false. -/
noncomputable def unitSolver : Solver Unit := fun B _ =>
  if B.rhs () (fun _ => False) then .proof (single False)
  else if B.rhs () (fun _ => True) ∧ B.rank () % 2 = 0 then .proof (single True)
  else if B.rhs () (fun _ => True) then .refutation (single True)
  else .refutation (single False)

theorem unitSolver_correct : SolverCorrect unitSolver := by
  intro B a
  obtain ⟨⟩ := a
  unfold unitSolver
  by_cases h0 : B.rhs () (fun _ => False)
  · simp only [h0, ite_true]
    exact ⟨⟨fun _ _ => h0, fun p hp => (hp 0).elim⟩, trivial⟩
  · simp only [h0, ite_false]
    by_cases h1 : B.rhs () (fun _ => True) ∧ B.rank () % 2 = 0
    · simp only [h1, and_self, ite_true]
      exact ⟨⟨fun _ _ => h1.1, fun p _ => ⟨_, single_minInf B p, h1.2⟩⟩, trivial⟩
    · simp only [h1, ite_false]
      by_cases h2 : B.rhs () (fun _ => True)
      · simp only [h2, ite_true]
        refine ⟨⟨fun _ _ h => h0 (B.mono () _ _ (fun _ hb => hb trivial) h),
          fun p _ => ⟨_, single_minInf B p, ?_⟩⟩, trivial⟩
        have : ¬ B.rank () % 2 = 0 := fun h => h1 ⟨h2, h⟩
        omega
      · simp only [h2, ite_false]
        exact ⟨⟨fun _ _ h => h2 (B.mono () _ _ (fun _ _ => trivial) h),
          fun p hp => (hp 0).elim⟩, trivial⟩

/-- With a correct solver, the algorithm returns evidence for every encoded equation system over
one ordinary instantiation. -/
example (B : Bes Unit) (hB : B.Encoded) (hk : B.kind () = .core) :
    ∃ r, solveWithEvidence unitSolver B () = some r :=
  solveWithEvidenceSucceeds unitSolver B () unitSolver_correct hB hk

end MercLibTest.Evidence
