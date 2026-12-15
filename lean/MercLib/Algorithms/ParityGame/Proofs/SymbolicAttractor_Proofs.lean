module

public import MercLib.Algorithms.ParityGame.SymbolicAttractor

@[expose] public section

/-!
# Proofs: symbolic attractor algorithms with layers

Machine-generated; may be freely edited or regenerated (see AGENTS.md). The headline theorems are
stated in `Challenges/ParityGame.lean` (human-vetted).
-/

namespace MercLib.ParityGame

variable {V S : Type*}

theorem attrFrontierCorrect (G : Game V) (O : SetOps S) (M : SetModel V G O)
    (X : S) (α : Player) (U : S) : AttrFrontierCorrect G O M X α U := by
  sorry

theorem attrChainingCorrect (G : Game V) (O : SetOps S) (M : SetModel V G O)
    (X : S) (α : Player) (U : S) : AttrChainingCorrect G O M X α U := by
  sorry

theorem chainLayersCorrect (G : Game V) (O : SetOps S) (M : SetModel V G O)
    (pulled frontier₀ : S) : ChainLayersCorrect G O M pulled frontier₀ := by
  sorry

theorem attrSaturationCorrect (G : Game V) (O : SetOps S) (M : SetModel V G O)
    (X : S) (α : Player) (U : S) : AttrSaturationCorrect G O M X α U := by
  sorry

end MercLib.ParityGame
