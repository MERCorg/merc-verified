module

public import MercLib.Algorithms.ParityGame.VerifyStrategy

@[expose] public section

/-!
# Proofs: strategy restriction and symbolic strategy verification

Machine-generated; may be freely edited or regenerated (see AGENTS.md). The headline theorems are
stated in `Challenges/ParityGame.lean` (human-vetted).
-/

namespace MercLib.ParityGame

variable {V S : Type*}

theorem preRestrictedCorrect (G : Game V) (O : SetOps S) (M : SetModel V G O)
    (α : Player) (pieces : List (List S)) (u v : S) :
    PreRestrictedCorrect G O M α pieces u v := by
  sorry

theorem verifySound (G : Game V) [Finite V] (O : SetOps S) (M : SetModel V G O)
    (alg : AttractorAlg) (α : Player) (W : S) (pieces : List (List S)) :
    VerifySound G O M alg α W pieces := by
  sorry

end MercLib.ParityGame
