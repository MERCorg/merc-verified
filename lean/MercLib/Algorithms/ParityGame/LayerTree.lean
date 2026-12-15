module

public import MercLib.Algorithms.ParityGame.SymbolicSets

@[expose] public section

/-!
# Balanced layer tree for querying a layered strategy

The `LayerTree` and `StrategyMoves` data structure of `merc_vpg` (`layered_strategy.rs`), written
generically over `SetOps S`.

A piece `[L₀, …, L_k]` is stored as a balanced binary tree over its layers. A node spanning layers
`[lo, hi)` caches `targets = L_lo ∪ … ∪ L_{hi-1}` and `sources = targets ∩ owned`, where `L₀`
contributes to `targets` only. Every ordered pair of layers `j < i` is separated at a unique inner
node (their lowest common ancestor), with `i` in the right subtree and `j` in the left subtree; a
query `(u, v)` visits only nodes whose `sources` meet `u` and whose `targets` meet `v`.

## Main definitions

- `LayerTree`, `LayerTree.build`, `LayerTree.visit`.
- `StrategyMoves.build`, `StrategyMoves.visit`.

## Main statements

- `LayerTreeMovesCorrect`: for a non-empty valid piece and valid `owned`, `u`, `v`, the union of
  `denote s × denote t` over the pairs returned by `LayerTree.visit` equals the exact set of
  `(x, y)` pairs permitted by the piece in `u × v` (or `u × Set.univ` when `v = none`).
-/

namespace MercLib.ParityGame

/-- A balanced binary tree over the layers of one strategy piece. -/
inductive LayerTree (S : Type*) where
  | leaf (targets sources : S) : LayerTree S
  | node (targets sources : S) (left right : LayerTree S) : LayerTree S
  deriving Repr

namespace LayerTree

variable {S : Type*}

/-- The union of all layers stored under this node. -/
def targets : LayerTree S → S
  | leaf t _ => t
  | node t _ _ _ => t

/-- The union of `L_i ∩ owned` for all layers `i ≥ 1` stored under this node. -/
def sources : LayerTree S → S
  | leaf _ s => s
  | node _ s _ _ => s

/-- Builds the balanced layer tree over `layers`, whose first layer has index `offset` in the
    piece. Leaf `offset = 0` has empty `sources`. -/
def build (O : SetOps S) (owned : S) (layers : List S) (offset : ℕ) : LayerTree S :=
  if h : layers.length ≤ 1 then
    let layer := layers.headD O.empty
    let sources := if offset == 0 then O.empty else O.inter layer owned
    leaf layer sources
  else
    let mid := layers.length / 2
    have htake : (layers.take mid).length < layers.length := by
      simp [List.length_take]; omega
    have hdrop : (layers.drop mid).length < layers.length := by
      simp [List.length_drop]; omega
    let left := build O owned (layers.take mid) offset
    let right := build O owned (layers.drop mid) (offset + mid)
    node (O.union left.targets right.targets) (O.union left.sources right.sources) left right
termination_by layers.length

/-- Returns the `(sources, targets)` pairs yielded by walking `t` for source filter `u` and
    optional target filter `v`, pruning subtrees whose cached `sources` miss `u` or whose cached
    `targets` miss `v`. -/
def visit (O : SetOps S) : LayerTree S → S → Option S → List (S × S)
  | leaf _ _, _, _ => []
  | node t s left right, u, v =>
    if O.isEmpty (O.inter u s) then []
    else if match v with | some v₀ => O.isEmpty (O.inter v₀ t) | none => false then []
    else
      let srcs := O.inter u right.sources
      let here :=
        if O.isEmpty srcs then []
        else
          let tgts := match v with
            | some v₀ => O.inter v₀ left.targets
            | none => left.targets
          if O.isEmpty tgts then [] else [(srcs, tgts)]
      here ++ visit O left u v ++ visit O right u v

end LayerTree

namespace StrategyMoves

variable {S : Type*}

/-- Prepares the pieces of a layered strategy as layer trees, dropping pieces with no sources. -/
def build (O : SetOps S) (owned : S) (pieces : List (List S)) : List (LayerTree S) :=
  pieces.filterMap fun layers =>
    if layers.length < 2 then none
    else
      let tree := LayerTree.build O owned layers 0
      if O.isEmpty tree.sources then none else some tree

/-- Collects all `(sources, targets)` pairs across the prepared piece trees. -/
def visit (O : SetOps S) (trees : List (LayerTree S)) (u : S) (v : Option S) : List (S × S) :=
  trees.flatMap fun tree => LayerTree.visit O tree u v

end StrategyMoves

variable {V S : Type*} (G : Game V)

/-- Contract for `LayerTree`: for a valid `owned`, a non-empty list of valid layers `piece`, valid
    `u`, and valid `v` (if given), every returned pair `(s, t)` is valid and the union of
    `denote s × denote t` over `LayerTree.visit` is exactly the set of pairs `(x, y)` with `x ∈ u`,
    `y ∈ v` (if given), `x ∈ owned`, and `x ∈ L_i`, `y ∈ L_j` for some `j < i`. -/
def LayerTreeMovesCorrect (O : SetOps S) (M : SetModel V G O) (owned : S) (piece : List S)
    (u : S) (v : Option S) : Prop :=
  M.Valid owned → piece ≠ [] → (∀ L ∈ piece, M.Valid L) → M.Valid u →
    (∀ v₀, v = some v₀ → M.Valid v₀) →
    let pairs := LayerTree.visit O (LayerTree.build O owned piece 0) u v
    (∀ p ∈ pairs, M.Valid p.1 ∧ M.Valid p.2) ∧
    ∀ x y : V,
      (∃ p ∈ pairs, x ∈ M.denote p.1 ∧ y ∈ M.denote p.2) ↔
        x ∈ M.denote u ∧ (∀ v₀, v = some v₀ → y ∈ M.denote v₀) ∧ x ∈ M.denote owned ∧
          ∃ (i j : ℕ) (hi : i < piece.length) (hj : j < i),
            x ∈ M.denote piece[i] ∧ y ∈ M.denote (piece[j]'(Nat.lt_trans hj hi))

end MercLib.ParityGame
