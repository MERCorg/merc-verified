module

public import MercLib.Algorithms.ParityGame.SymbolicAttractor

@[expose] public section

/-!
# Symbolic Zielonka's algorithm with layered strategies

Zielonka's recursive parity-game solver over an abstract finite-set model `SetOps S`, producing
both the winning regions and a `LayeredStrategy` (list of pieces) for each player, matching
`merc_vpg`'s `symbolic_zielonka.rs`.

The solver is parameterised by `AttractorAlg` (frontier, chaining, or saturation). In the `else`
branch, only the opponent's pieces from the first recursive call are kept (together with the second
attractor's layers); player `α`'s pieces from the first call are discarded because they may move
into `B`.

## Main definitions

- `SymbolicSolution`: winning regions and layered-strategy pieces for both players.
- `zielonkaLayeredAux`, `zielonkaLayered`.

## Main statements

- `ZielonkaLayeredCorrect`: for any valid `SetModel` of a finite parity game `G` and any
  `AttractorAlg`, `zielonkaLayered` returns valid regions partitioning `Set.univ` and valid layered
  strategies winning each player's region (`Game.MovesWin`).
-/

namespace MercLib.ParityGame

variable {S : Type*}

/-- Output of the symbolic Zielonka solver: winning regions and layered-strategy pieces. -/
structure SymbolicSolution (S : Type*) where
  win : Player → S
  pieces : Player → List (List S)

/-- Empty symbolic solution. -/
def SymbolicSolution.empty (O : SetOps S) : SymbolicSolution S where
  win := fun _ => O.empty
  pieces := fun _ => []

/-- Appends a piece to a player's layered strategy, dropping trivial pieces of length `< 2`. -/
def pushPiece (pieces : List (List S)) (layers : List S) : List (List S) :=
  if layers.length ≥ 2 then pieces ++ [layers] else pieces

/-- Zielonka's recursive solver on subgame `X` over `SetOps S`, returning winning regions and
    layered-strategy pieces. -/
def zielonkaLayeredAux (O : SetOps S) (alg : AttractorAlg) (X : S) : SymbolicSolution S :=
  if O.isEmpty X then
    SymbolicSolution.empty O
  else
    match O.maxPrioBlock X with
    | none => SymbolicSolution.empty O
    | some (d, U) =>
      let α := Player.ofPrio d
      let (A, layersA) := runAttractor O alg X α U O.empty
      let rem := O.diff X A
      if _h₁ : O.card rem < O.card X then
        let r₁ := zielonkaLayeredAux O alg rem
        if O.isEmpty (r₁.win α.opp) then
          let pα := pushPiece (pushPiece (r₁.pieces α) layersA) [X, O.inter U (O.playerSet α)]
          { win := fun p => if p = α then X else O.empty
            pieces := fun p => if p = α then pα else [] }
        else
          let (B, layersB) := runAttractor O alg X α.opp (r₁.win α.opp) O.empty
          let rem₂ := O.diff X B
          if _h₂ : O.card rem₂ < O.card X then
            let r₂ := zielonkaLayeredAux O alg rem₂
            let pOpp := pushPiece (r₁.pieces α.opp ++ r₂.pieces α.opp) layersB
            { win := fun p => if p = α then r₂.win α else O.union (r₂.win α.opp) B
              pieces := fun p => if p = α then r₂.pieces α else pOpp }
          else
            SymbolicSolution.empty O
      else
        SymbolicSolution.empty O
termination_by O.card X

/-- Symbolic Zielonka's algorithm with layered strategies on the whole game. -/
def zielonkaLayered (O : SetOps S) (alg : AttractorAlg) : SymbolicSolution S :=
  zielonkaLayeredAux O alg O.allVertices

variable {V : Type*} (G : Game V)

/-- Contract: on a finite parity game `G` modelled by `M : SetModel V G O`, `zielonkaLayered O alg`
    returns valid winning regions that partition `Set.univ` and valid layered strategies whose
    `LayeredMoves` win each player's region (`Game.MovesWin`). -/
def ZielonkaLayeredCorrect (O : SetOps S) (M : SetModel V G O) (alg : AttractorAlg) : Prop :=
  let sol := zielonkaLayered O alg
  (∀ i, M.Valid (sol.win i)) ∧
  (∀ i, ∀ piece ∈ sol.pieces i, ∀ L ∈ piece, M.Valid L) ∧
  M.denote (sol.win .zero) ∪ M.denote (sol.win .one) = Set.univ ∧
  Disjoint (M.denote (sol.win .zero)) (M.denote (sol.win .one)) ∧
  ∀ i, G.MovesWin Set.univ i
    (G.LayeredMoves Set.univ i ((sol.pieces i).map (·.map M.denote)))
    (M.denote (sol.win i))

end MercLib.ParityGame
