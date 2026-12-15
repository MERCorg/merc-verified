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

/-- **An attractor layering forces play into `U`.** -/
theorem Game.layeredAttractorForces (G : Game V) (X : Set V) (α : Player) (U : Set V)
    (ls : List (Set V)) : G.LayeredAttractorForces X α U ls := by
  sorry

end MercLib.ParityGame
