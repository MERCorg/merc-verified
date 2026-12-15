module

public import MercLib.Algorithms.ParityGame.SymbolicSets

@[expose] public section

/-!
# Symbolic attractor algorithms with layers

The three symbolic attractor algorithms of `merc_vpg` (`SymbolicParityGame::attractor_frontier`,
`attractor_chaining`, `attractor_saturation` and `chain_layers`), written generically over
`SetOps S`:

* `attrFrontier`: computes control predecessors from the frontier `todo` added in the previous
  iteration, producing one layer per iteration.
* `attrChaining`: chains the `α`-predecessor step through the transition groups one by one so that
  vertices added by an earlier group enter the frontier of later groups immediately, then adds the
  forced opponent vertices.
* `attrSaturation`: alternates constrained backward saturation `preSat (X ∩ V_α) Z` (splitting what
  it pulls in into layers with `chainLayers`) with forced opponent steps from the vertices added
  since the previous check.

All three accept a set `I` of unexplored vertices excluded from forced opponent steps; the base
contracts here cover total games (`I = O.empty`).

## Main definitions

- `controlPredecessors`, `attrFrontier`, `attrChaining`, `chainLayers`, `attrSaturation`.
- `AttractorAlg`, `runAttractor`.

## Main statements

- `AttrFrontierCorrect`, `AttrChainingCorrect`, `ChainLayersCorrect`, `AttrSaturationCorrect`.
-/

namespace MercLib.ParityGame

variable {S : Type*}

/-- The control predecessors of `todo` inside `u` (with `outside` the complement of the current
    attractor and `incomplete` the unexplored opponent vertices never forced): every `α`-vertex in
    `u` with an edge into `todo`, and every opponent vertex in `u \ incomplete` with an edge into
    `todo` and no edge into `outside`. -/
def controlPredecessors (O : SetOps S) (α : Player) (todo u outside incomplete : S) : S := Id.run do
  let alphaCands := O.inter u (O.playerSet α)
  let alphaPred := O.pre alphaCands todo
  let oppCands := O.diff (O.inter u (O.playerSet α.opp)) incomplete
  let mut forced := O.pre oppCands todo
  for g in List.finRange O.numGroups do
    forced := O.diff forced (O.preGroup g forced outside)
  return O.union alphaPred forced

/-- Frontier attractor of `U` for player `α` inside `X` (with `I` excluded from forced steps),
    returning `(Z, layers)`. -/
def attrFrontier (O : SetOps S) (X : S) (α : Player) (U I : S) : S × List S := Id.run do
  let mut Z := U
  let mut todo := U
  let mut outside := O.diff X Z
  let mut layers := [U]
  while !O.isEmpty todo do
    let pred := controlPredecessors O α todo outside outside I
    todo := O.diff pred Z
    if !O.isEmpty todo then
      layers := layers ++ [todo]
    Z := O.union Z todo
    outside := O.diff outside todo
  return (Z, layers)

/-- Chaining attractor of `U` for player `α` inside `X` (with `I` excluded from forced steps),
    returning `(Z, layers)`. Each group's `α`-predecessors immediately join the frontier for the
    remaining groups of the iteration. -/
def attrChaining (O : SetOps S) (X : S) (α : Player) (U I : S) : S × List S := Id.run do
  let mut Z := U
  let mut todo := U
  let mut outside := O.diff X Z
  let mut layers := [U]
  while !O.isEmpty todo do
    let mut frontier := todo
    for g in List.finRange O.numGroups do
      let alphaCands := O.inter outside (O.playerSet α)
      let added := O.preGroup g alphaCands frontier
      if !O.isEmpty added then
        layers := layers ++ [added]
        Z := O.union Z added
        outside := O.diff outside added
        frontier := O.union frontier added
    let oppCands := O.diff (O.inter outside (O.playerSet α.opp)) I
    let mut forced := O.pre oppCands frontier
    for g in List.finRange O.numGroups do
      forced := O.diff forced (O.preGroup g forced outside)
    if !O.isEmpty forced then
      layers := layers ++ [forced]
      Z := O.union Z forced
      outside := O.diff outside forced
      frontier := O.union frontier forced
    todo := O.diff frontier todo
  return (Z, layers)

/-- Splits `pulled` into layers by chaining the transition groups backward from `frontier₀`: every
    vertex of a returned layer has an edge into `frontier₀` or into an earlier returned layer.
    Stops if a full pass over all groups adds nothing. -/
def chainLayers (O : SetOps S) (pulled frontier₀ : S) : List S := Id.run do
  let mut remaining := pulled
  let mut frontier := frontier₀
  let mut layers : List S := []
  while !O.isEmpty remaining do
    let mut added := O.empty
    for g in List.finRange O.numGroups do
      let layer := O.preGroup g remaining frontier
      if !O.isEmpty layer then
        remaining := O.diff remaining layer
        frontier := O.union frontier layer
        added := O.union added layer
        layers := layers ++ [layer]
    if O.isEmpty added then
      break
    frontier := added
  return layers

/-- Saturation attractor of `U` for player `α` inside `X` (with `I` excluded from forced steps),
    returning `(Z, layers)`. Alternates constrained backward saturation with constant constraint
    `X ∩ V_α` (splitting the newly added `α`-vertices with `chainLayers`) and forced opponent steps
    from the vertices added since the previous check. -/
def attrSaturation (O : SetOps S) (X : S) (α : Player) (U I : S) : S × List S := Id.run do
  let mut Z := U
  let mut layers := [U]
  let mut added := U
  let constraint := O.inter X (O.playerSet α)
  let mut running := true
  while running do
    let saturated := O.preSat constraint Z
    let pulledIn := O.diff saturated Z
    layers := layers ++ chainLayers O pulledIn added
    added := O.union added pulledIn
    Z := saturated
    let outside := O.diff X Z
    let oppCands := O.diff (O.inter outside (O.playerSet α.opp)) I
    let mut forced := O.pre oppCands added
    for g in List.finRange O.numGroups do
      forced := O.diff forced (O.preGroup g forced outside)
    if O.isEmpty forced then
      running := false
    else
      layers := layers ++ [forced]
      Z := O.union Z forced
      added := forced
  return (Z, layers)

/-- Selects which symbolic attractor algorithm `runAttractor` and `zielonkaLayered` use. -/
inductive AttractorAlg where
  | frontier
  | chaining
  | saturation
  deriving DecidableEq, Repr

/-- Dispatches to the chosen symbolic attractor algorithm. -/
def runAttractor (O : SetOps S) (alg : AttractorAlg) (X : S) (α : Player) (U I : S) :
    S × List S :=
  match alg with
  | .frontier => attrFrontier O X α U I
  | .chaining => attrChaining O X α U I
  | .saturation => attrSaturation O X α U I

variable {V : Type*} (G : Game V)

/-- Contract for `attrFrontier` on a total subgame `X` with `U ⊆ X` and no incomplete vertices:
    the result is valid, denotes `G.attr (denote X) α (denote U)`, and its layers are valid and
    form an `AttrLayers` witness. -/
def AttrFrontierCorrect (O : SetOps S) (M : SetModel V G O) (X : S) (α : Player) (U : S) : Prop :=
  M.Valid X → M.Valid U → G.IsSubgame (M.denote X) → M.denote U ⊆ M.denote X →
    let res := attrFrontier O X α U O.empty
    M.Valid res.1 ∧ (∀ L ∈ res.2, M.Valid L) ∧
      M.denote res.1 = G.attr (M.denote X) α (M.denote U) ∧
      G.AttrLayers (M.denote X) α (M.denote U) (res.2.map M.denote)

/-- Contract for `attrChaining` on a total subgame `X` with `U ⊆ X` and no incomplete vertices. -/
def AttrChainingCorrect (O : SetOps S) (M : SetModel V G O) (X : S) (α : Player) (U : S) : Prop :=
  M.Valid X → M.Valid U → G.IsSubgame (M.denote X) → M.denote U ⊆ M.denote X →
    let res := attrChaining O X α U O.empty
    M.Valid res.1 ∧ (∀ L ∈ res.2, M.Valid L) ∧
      M.denote res.1 = G.attr (M.denote X) α (M.denote U) ∧
      G.AttrLayers (M.denote X) α (M.denote U) (res.2.map M.denote)

/-- Contract for `chainLayers`: if every vertex of `pulled` reaches `frontier₀` along edges staying
    inside `pulled`, then the returned layers are valid, pairwise disjoint, partition `pulled`, and
    every vertex of layer `i` has an edge into `frontier₀` or an earlier returned layer `j < i`. -/
def ChainLayersCorrect (O : SetOps S) (M : SetModel V G O) (pulled frontier₀ : S) : Prop :=
  M.Valid pulled → M.Valid frontier₀ →
    Disjoint (M.denote pulled) (M.denote frontier₀) →
    M.denote pulled ⊆ {x | G.PreReach (M.denote pulled) (M.denote frontier₀) x} →
    let ls := chainLayers O pulled frontier₀
    (∀ L ∈ ls, M.Valid L) ∧
      (ls.map M.denote).Pairwise Disjoint ∧
      (⋃ i : Fin ls.length, M.denote ls[i]) = M.denote pulled ∧
      ∀ (i : ℕ) (hi : i < ls.length), ∀ v ∈ M.denote ls[i],
        ∃ w, G.edge v w ∧
          (w ∈ M.denote frontier₀ ∨ ∃ (j : ℕ) (hj : j < i),
            w ∈ M.denote (ls[j]'(Nat.lt_trans hj hi)))

/-- Contract for `attrSaturation` on a total subgame `X` with `U ⊆ X` and no incomplete vertices. -/
def AttrSaturationCorrect (O : SetOps S) (M : SetModel V G O) (X : S) (α : Player) (U : S) : Prop :=
  M.Valid X → M.Valid U → G.IsSubgame (M.denote X) → M.denote U ⊆ M.denote X →
    let res := attrSaturation O X α U O.empty
    M.Valid res.1 ∧ (∀ L ∈ res.2, M.Valid L) ∧
      M.denote res.1 = G.attr (M.denote X) α (M.denote U) ∧
      G.AttrLayers (M.denote X) α (M.denote U) (res.2.map M.denote)

end MercLib.ParityGame
