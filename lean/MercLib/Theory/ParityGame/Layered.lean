module

public import MercLib.Theory.ParityGame.Attractor

open Cslib (ωSequence)

@[expose] public section

/-!
# Layered strategies and attractor layerings

A set-valued winning strategy for a symbolic parity-game solver (`LayeredStrategy` in
`merc_vpg`): instead of storing an edge relation over pairs of vertices, a strategy is a list of
*pieces* `[L₀, L₁, …, L_k]`. From a vertex `v` of player `α` in layer `L_i` (`i ≥ 1`), the piece
allows moving along any edge of the game into an earlier layer `L_j` (`j < i`). A layered strategy
wins a region `W` when every vertex of `α` in `W` has at least one allowed move in the subgame and
every positional strategy that chooses among those moves wins from every vertex of `W`.

## Main definitions

- `LayeredStrategy`: a list of pieces, each piece a list of vertex sets.
- `Game.PieceMoves`, `Game.LayeredMoves`: the move relation permitted by one piece or by a list of
  pieces inside a subgame `X`.
- `Game.MovesWin`: a set-valued move relation wins `W` for player `α` in `X`.
- `Game.AttrLayers`: a list of layers `[L₀, …, L_k]` witnessing an attractor of `U` for `α` in `X`.

## Main statements

- `Game.LayeredAttractorForces`: any valid attractor layering gives every `α`-vertex in
  `attr X α U \ U` a move into an earlier layer and forces every conforming play starting in
  `attr X α U` to reach `U`.
-/

namespace MercLib.ParityGame

variable {V : Type*}

/-- A layered strategy of one player: a list of pieces `[L₀, …, L_k]`, where each piece is a list
    of vertex sets. -/
abbrev LayeredStrategy (V : Type*) := List (List (Set V))

namespace Game

variable (G : Game V)

/-- The moves permitted to player `α` inside `X` by one piece `[L₀, …, L_k]`: from a vertex `v ∈ X`
    owned by `α` in some layer `L_i` (`i ≥ 1`) along an edge of `G` to a vertex `w ∈ X` in some
    strictly earlier layer `L_j` (`j < i`). Overlapping layers give the union of their moves. -/
def PieceMoves (X : Set V) (α : Player) (piece : List (Set V)) (v w : V) : Prop :=
  v ∈ X ∧ w ∈ X ∧ G.owner v = α ∧ G.edge v w ∧
    ∃ (i j : ℕ) (hi : i < piece.length) (hj : j < i),
      v ∈ piece[i] ∧ w ∈ piece[j]'(Nat.lt_trans hj hi)

/-- The moves permitted to player `α` inside `X` by a layered strategy: the union over its
    pieces. -/
def LayeredMoves (X : Set V) (α : Player) (ls : LayeredStrategy V) (v w : V) : Prop :=
  ∃ piece ∈ ls, G.PieceMoves X α piece v w

/-- A set-valued move relation `M` wins `W` for player `α` in the subgame `X`: every vertex of `α`
    in `W` has an `M`-move to a successor in `X` (ruling out an empty `M`), and every positional
    strategy that only takes `M`-moves on `W` wins from every vertex of `W` in `X`. -/
def MovesWin (X : Set V) (α : Player) (M : V → V → Prop) (W : Set V) : Prop :=
  (∀ v ∈ W, G.owner v = α → ∃ w ∈ X, G.edge v w ∧ M v w) ∧
  ∀ σ : Strategy V, (∀ v ∈ W, G.owner v = α → M v (σ v)) → ∀ v ∈ W, G.WinsFrom X α σ v

/-- `ls = [L₀, …, L_k]` is a valid attractor layering of `U` for player `α` in `X`:
    * `ls` is non-empty with `L₀ = U`;
    * the layers are pairwise disjoint and their union is `G.attr X α U`;
    * every vertex of `α` in `L_i` (`i ≥ 1`) has a successor in `L₀ ∪ … ∪ L_{i-1}`;
    * every vertex of the opponent in `L_i` (`i ≥ 1`) has all its successors in `X` inside
      `L₀ ∪ … ∪ L_{i-1}`. -/
def AttrLayers (X : Set V) (α : Player) (U : Set V) (ls : List (Set V)) : Prop :=
  ∃ hne : ls ≠ [],
    ls[0]'(List.length_pos_of_ne_nil hne) = U ∧
    ls.Pairwise Disjoint ∧
    (⋃ i : Fin ls.length, ls[i]) = G.attr X α U ∧
    ∀ (i : ℕ) (hi : i < ls.length), 0 < i → ∀ v ∈ ls[i],
      (G.owner v = α →
        ∃ (j : ℕ) (hj : j < i), ∃ w ∈ ls[j]'(Nat.lt_trans hj hi), G.edge v w) ∧
      (G.owner v ≠ α →
        ∀ w ∈ X, G.edge v w → ∃ (j : ℕ) (hj : j < i), w ∈ ls[j]'(Nat.lt_trans hj hi))

/-- **An attractor layering forces play into `U`.** For a subgame `X`, `U ⊆ X`, and a valid
    attractor layering `ls` of `U` for `α` in `X`:
    1. every `α`-vertex in `G.attr X α U \ U` has a `PieceMoves`-move into an earlier layer;
    2. every play in `X` starting in `G.attr X α U` and conforming to a positional strategy `σ`
       that takes only `PieceMoves`-moves on `G.attr X α U \ U` eventually reaches `U`. -/
def LayeredAttractorForces (X : Set V) (α : Player) (U : Set V) (ls : List (Set V)) : Prop :=
  G.IsSubgame X → U ⊆ X → G.AttrLayers X α U ls →
    (∀ v ∈ G.attr X α U, v ∉ U → G.owner v = α → ∃ w, G.PieceMoves X α ls v w) ∧
    ∀ σ : Strategy V,
      (∀ v ∈ G.attr X α U, v ∉ U → G.owner v = α → G.PieceMoves X α ls v (σ v)) →
      ∀ p : ωSequence V, G.ConformingPlay X α σ p → p 0 ∈ G.attr X α U → ∃ n, p n ∈ U

end Game

end MercLib.ParityGame
