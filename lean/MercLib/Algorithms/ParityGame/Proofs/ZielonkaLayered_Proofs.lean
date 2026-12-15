module

public import MercLib.Algorithms.ParityGame.ZielonkaLayered

@[expose] public section

/-!
# Proofs: symbolic Zielonka's algorithm with layered strategies

Machine-generated; may be freely edited or regenerated (see AGENTS.md). The headline theorem is
stated in `Challenges/ParityGame.lean` (human-vetted).
-/

namespace MercLib.ParityGame

variable {V S : Type*}

theorem zielonkaLayeredCorrect (G : Game V) [Finite V] (O : SetOps S) (M : SetModel V G O)
    (alg : AttractorAlg) : ZielonkaLayeredCorrect G O M alg := by
  sorry

end MercLib.ParityGame
