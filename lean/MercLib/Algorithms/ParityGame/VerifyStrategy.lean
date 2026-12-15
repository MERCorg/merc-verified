module

public import MercLib.Algorithms.ParityGame.LayerTree
public import MercLib.Algorithms.ParityGame.ZielonkaLayered

@[expose] public section

/-!
# Strategy restriction and symbolic strategy verification

Models `SymbolicParityGame::apply_strategy` and `verify_symbolic_strategy` of `merc_vpg`
(`symbolic_parity_game.rs`, `verify_symbolic.rs`) over `SetOps S`:

* `preGroupRestricted`, `preRestricted` and `succGroupRestricted`, `succRestricted` compute
  predecessors and successors in the game where player `α`'s moves are restricted to a layered
  strategy queried through its `LayerTree`s.
* `restrictOps` builds the 1-player restricted `SetOps S` in which player `α`'s moves are
  restricted to `pieces` and `α.opp` controls all vertices (resolving all nondeterminism in
  `pieces`). Checking `α`'s winning region in this 1-player game certifies `Game.MovesWin` (every
  positional refinement of `pieces` wins), whereas keeping `α` as owner of `V_α` would only certify
  that some positional refinement wins.
* `verifyStrategy` removes `α`-sinks and their backward-reachable vertices in the restricted game,
  checks that `W` is closed under all restricted edges (`escapes = ∅`, which `merc_vpg`'s
  `verify_symbolic_strategy` does not check separately because it compares both players' full
  winning regions), and checks that `W` lies inside `α`'s winning region of the resulting total
  1-player subgame.

## Main definitions

- `preGroupRestricted`, `preRestricted`, `succGroupRestricted`, `succRestricted`, `restrictOps`.
- `verifyStrategy`.

## Main statements

- `PreRestrictedCorrect`: `preRestricted` denotes the exact predecessors under the edges allowed
  by `α`'s layered strategy.
- `VerifySound`: if `verifyStrategy` accepts `(W, pieces)` for player `α`, then `pieces` wins `W`
  for `α` in `G` (`Game.MovesWin`).
-/

namespace MercLib.ParityGame

variable {S : Type*}

/-- Restricted group-`g` predecessors in `u` of `v`: opponent vertices use all edges of group `g`,
    while vertices of `α` use only edges permitted by `trees`. -/
def preGroupRestricted (O : SetOps S) (α : Player) (trees : List (LayerTree S))
    (g : Fin O.numGroups) (u v : S) : S :=
  let owned := O.playerSet α
  let oppPart := O.preGroup g (O.diff u owned) v
  let ownPart := (StrategyMoves.visit O trees u (some v)).foldl
    (fun acc (srcs, tgts) => O.union acc (O.preGroup g srcs tgts)) O.empty
  O.union oppPart ownPart

/-- Restricted predecessors in `u` of `v` across all transition groups. -/
def preRestricted (O : SetOps S) (α : Player) (trees : List (LayerTree S)) (u v : S) : S :=
  (List.finRange O.numGroups).foldl (fun acc g => O.union acc (preGroupRestricted O α trees g u v))
    O.empty

/-- Restricted group-`g` successors in `v` of `u`: opponent vertices use all edges of group `g`,
    while vertices of `α` use only edges permitted by `trees`. -/
def succGroupRestricted (O : SetOps S) (α : Player) (trees : List (LayerTree S))
    (g : Fin O.numGroups) (u v : S) : S :=
  let owned := O.playerSet α
  let oppPart := O.succGroup g (O.diff u owned) v
  let ownPart := (StrategyMoves.visit O trees u (some v)).foldl
    (fun acc (srcs, tgts) => O.union acc (O.succGroup g srcs tgts)) O.empty
  O.union oppPart ownPart

/-- Restricted successors in `v` of `u` across all transition groups. -/
def succRestricted (O : SetOps S) (α : Player) (trees : List (LayerTree S)) (u v : S) : S :=
  (List.finRange O.numGroups).foldl (fun acc g => O.union acc (succGroupRestricted O α trees g u v))
    O.empty

/-- The 1-player `SetOps` obtained by restricting player `α`'s edges to `pieces` and giving
    `α.opp` ownership of all vertices, so that `α` wins a vertex iff every play consistent with
    `pieces` from that vertex is won by `α`.

    Note: `preSat` is inherited unrestricted from `O`, so callers must not run `.saturation` on
    `restrictOps O α pieces` (matching `merc_vpg`, where `attractor` falls back to chaining on a
    restricted game). -/
def restrictOps (O : SetOps S) (α : Player) (pieces : List (List S)) : SetOps S :=
  let trees := StrategyMoves.build O (O.playerSet α) pieces
  { O with
    playerSet := fun p => if p = α then O.empty else O.allVertices
    preGroup := preGroupRestricted O α trees
    succGroup := succGroupRestricted O α trees }

/-- Verifies that the layered strategy `pieces` wins `W` for player `α`:
    1. finds all `α`-vertices that have no move under `pieces` (`sinksα`), and removes their
       `α.opp`-attractor `dead` in the 1-player restricted game so the remainder `total` is total;
    2. checks that `W` is closed under all restricted edges (no vertex of `W` can leave `W` under
       `pieces` or an opponent move);
    3. solves the total 1-player subgame `total` (using `chaining` if `alg = .saturation`) and
       checks that `W ⊆ sol.win α`. -/
def verifyStrategy (O : SetOps S) (alg : AttractorAlg) (α : Player) (W : S)
    (pieces : List (List S)) : Bool :=
  let trees := StrategyMoves.build O (O.playerSet α) pieces
  let own := O.playerSet α
  let sinksα := O.diff own (preRestricted O α trees own O.allVertices)
  let restricted := restrictOps O α pieces
  let verifyAlg := match alg with
    | .saturation => .chaining
    | other => other
  let dead := (runAttractor restricted verifyAlg O.allVertices α.opp sinksα O.empty).1
  let total := O.diff O.allVertices dead
  let escapes := succRestricted O α trees W (O.diff O.allVertices W)
  if !O.isEmpty escapes then
    false
  else
    let sol := zielonkaLayeredAux restricted verifyAlg total
    O.isEmpty (O.diff W (sol.win α))

variable {V : Type*} (G : Game V)

/-- Contract for `preRestricted`: for valid `pieces`, `u` and `v`, `preRestricted` is valid and
    denotes the vertices of `u` with an edge into `v` that, when owned by `α`, is permitted by the
    layered strategy `pieces`. -/
def PreRestrictedCorrect (O : SetOps S) (M : SetModel V G O) (α : Player)
    (pieces : List (List S)) (u v : S) : Prop :=
  (∀ piece ∈ pieces, ∀ L ∈ piece, M.Valid L) → M.Valid u → M.Valid v →
    let trees := StrategyMoves.build O (O.playerSet α) pieces
    let res := preRestricted O α trees u v
    M.Valid res ∧
      M.denote res = {x ∈ M.denote u | ∃ y ∈ M.denote v, G.edge x y ∧
        (G.owner x = α → G.LayeredMoves Set.univ α (pieces.map (·.map M.denote)) x y)}

/-- Contract (soundness of symbolic verification): if `verifyStrategy` accepts `(W, pieces)` for
    player `α` on a finite parity game `G` modelled by `M`, then `pieces` wins `W` for `α` in `G`
    (`Game.MovesWin`). -/
def VerifySound (O : SetOps S) (M : SetModel V G O) (alg : AttractorAlg) (α : Player) (W : S)
    (pieces : List (List S)) : Prop :=
  M.Valid W → (∀ piece ∈ pieces, ∀ L ∈ piece, M.Valid L) →
    verifyStrategy O alg α W pieces = true →
      G.MovesWin Set.univ α (G.LayeredMoves Set.univ α (pieces.map (·.map M.denote))) (M.denote W)

end MercLib.ParityGame
