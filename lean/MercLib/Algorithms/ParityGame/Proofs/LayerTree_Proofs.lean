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

theorem layerTreeMovesCorrect (G : Game V) (O : SetOps S) (M : SetModel V G O)
    (owned : S) (piece : List S) (u : S) (v : Option S) :
    LayerTreeMovesCorrect G O M owned piece u v := by
  sorry

end MercLib.ParityGame
