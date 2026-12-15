module

public import MercLib.Algorithms.LDD.PreSaturation

@[expose] public section

/-!
# Proofs: constrained backward saturation on list decision diagrams

Machine-generated; may be freely edited or regenerated (see AGENTS.md). The headline theorems are
stated in `Challenges/LDD.lean` (human-vetted).
-/

namespace MercLib.LDD

variable {α : Type*} [LinearOrder α]

theorem saturatePreCorrect (E : List (Event α)) (n p : ℕ) (C X : Ldd α) :
    SaturatePreCorrect E n p C X := by
  sorry

theorem saturatePreTerminates (E : List (Event α)) (n p : ℕ) (C X : Ldd α) :
    SaturatePreTerminates E n p C X := by
  sorry

end MercLib.LDD
