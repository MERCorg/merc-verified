module

public import MercLib.Theory.ParityGame.Layered
public import Mathlib.Data.Set.Card

@[expose] public section

/-!
# Abstract finite-set model for symbolic parity-game algorithms

The symbolic parity-game algorithms of `merc_vpg` (`SymbolicParityGame`) are expressed once over an
abstract finite-set representation `SetOps S` (such as `Finset V` for executable tests or `Ldd α`
for the decision-diagram implementation). A `SetModel V G O` certifies that `O` faithfully models
the finite subsets of vertices and the transition groups of a parity game `G : Game V` under a
well-formedness invariant `Valid` and an interpretation `denote : S → Set V`.

## Main definitions

- `Game.PreReach`: the least fixed point `μY. X ∪ (C ∩ pre(Y))` of constrained backward
  reachability in a parity game `G`.
- `SetOps`: the executable set, priority, group-predecessor/successor and constrained-saturation
  operations on a carrier `S`.
- `SetModel`: the correctness laws linking a `SetOps S` to a `Game V` via `denote` and `Valid`.
- `SetOps.isEmpty`, `SetOps.pre`, `SetOps.succ`, `SetOps.maxPrioBlock`: derived operations.
-/

namespace MercLib.ParityGame

variable {V : Type*}

/-- `G.PreReach C X x`: from `x`, zero or more edges of `G` staying inside `C` before reaching `X`
    reach a vertex of `X`. As a set of vertices, `{x | G.PreReach C X x}` is the least fixed point
    `μY. X ∪ (C ∩ pre(Y))`. -/
inductive Game.PreReach (G : Game V) (C X : Set V) : V → Prop
  | base {x : V} : x ∈ X → G.PreReach C X x
  | step {x y : V} : x ∈ C → G.edge x y → G.PreReach C X y → G.PreReach C X x

/-- The executable operations on a symbolic vertex-set representation `S` used by the symbolic
    parity-game algorithms (`merc_vpg`). The semantic laws are packaged separately in `SetModel` so
    that algorithms and concrete tests require no proof obligations to execute. -/
structure SetOps (S : Type*) where
  /-- Structural equality test on valid representations (e.g. canonical LDD root comparison). -/
  decEq : DecidableEq S
  /-- Cardinality of a valid set, used for termination of Zielonka's recursion. -/
  card : S → ℕ
  /-- The empty set `∅`. -/
  empty : S
  /-- Set union `a ∪ b`. -/
  union : S → S → S
  /-- Set intersection `a ∩ b`. -/
  inter : S → S → S
  /-- Set difference `a \ b`. -/
  diff : S → S → S
  /-- The set of all vertices of the game. -/
  allVertices : S
  /-- The vertices owned by player `α`. -/
  playerSet : Player → S
  /-- The priority blocks `(c, V_c)` of the game. -/
  prios : List (ℕ × S)
  /-- The number of transition groups partitioning the edge relation. -/
  numGroups : ℕ
  /-- `preGroup g u v`: the vertices in `u` with a group-`g` edge into `v`. -/
  preGroup : Fin numGroups → S → S → S
  /-- `succGroup g u v`: the vertices in `v` with an incoming group-`g` edge from `u`. -/
  succGroup : Fin numGroups → S → S → S
  /-- `preSat C X`: constrained backward reachability `μY. X ∪ (C ∩ pre(Y))`. -/
  preSat : S → S → S

namespace SetOps

variable {S : Type*} (O : SetOps S)

/-- Tests whether `a` is the empty set. -/
def isEmpty (a : S) : Bool :=
  @decide (a = O.empty) (O.decEq a O.empty)

/-- The predecessors in `u` of `v` across all transition groups. -/
def pre (u v : S) : S :=
  (List.finRange O.numGroups).foldl (fun acc g => O.union acc (O.preGroup g u v)) O.empty

/-- The successors in `v` of `u` across all transition groups. -/
def succ (u v : S) : S :=
  (List.finRange O.numGroups).foldl (fun acc g => O.union acc (O.succGroup g u v)) O.empty

/-- The highest priority occurring in `X`, together with the vertices of `X` carrying that priority,
    or `none` if no priority block intersects `X`. -/
def maxPrioBlock (X : S) : Option (ℕ × S) :=
  O.prios.foldl (fun best (c, block) =>
    let U := O.inter X block
    if O.isEmpty U then best
    else match best with
      | none => some (c, U)
      | some (d, _) => if d < c then some (c, U) else best) none

end SetOps

/-- Semantic specification certifying that `O : SetOps S` faithfully models the finite vertex sets
    and transition groups of `G : Game V` under a well-formedness predicate `Valid` and
    interpretation `denote : S → Set V`. -/
structure SetModel (V : Type*) (G : Game V) {S : Type*} (O : SetOps S) where
  /-- The set of vertices represented by a value of `S`. -/
  denote : S → Set V
  /-- Well-formedness invariant preserved by every operation (e.g. `Ldd.WellFormed n`). -/
  Valid : S → Prop
  /-- Every valid representation denotes a finite set of vertices. -/
  denote_finite : ∀ a, Valid a → (denote a).Finite
  /-- Canonicity: valid representations are equal iff they denote the same set. -/
  ext : ∀ a b, Valid a → Valid b → (a = b ↔ denote a = denote b)
  /-- `card` computes the cardinality of valid sets. -/
  card_eq : ∀ a, Valid a → O.card a = (denote a).ncard
  empty_valid : Valid O.empty
  empty_denote : denote O.empty = ∅
  union_valid : ∀ a b, Valid a → Valid b → Valid (O.union a b)
  union_denote : ∀ a b, Valid a → Valid b → denote (O.union a b) = denote a ∪ denote b
  inter_valid : ∀ a b, Valid a → Valid b → Valid (O.inter a b)
  inter_denote : ∀ a b, Valid a → Valid b → denote (O.inter a b) = denote a ∩ denote b
  diff_valid : ∀ a b, Valid a → Valid b → Valid (O.diff a b)
  diff_denote : ∀ a b, Valid a → Valid b → denote (O.diff a b) = denote a \ denote b
  allVertices_valid : Valid O.allVertices
  allVertices_denote : denote O.allVertices = Set.univ
  playerSet_valid : ∀ α, Valid (O.playerSet α)
  playerSet_denote : ∀ α, denote (O.playerSet α) = {v | G.owner v = α}
  prios_valid : ∀ p ∈ O.prios, Valid p.2
  prios_denote : ∀ p ∈ O.prios, denote p.2 = {v | G.prio v = p.1}
  prios_cover : ∀ v : V, ∃ p ∈ O.prios, G.prio v = p.1
  /-- The edge relation of each transition group. -/
  groupEdge : Fin O.numGroups → V → V → Prop
  /-- The transition groups cover exactly the edges of `G`. -/
  edge_eq : ∀ v w, G.edge v w ↔ ∃ g, groupEdge g v w
  preGroup_valid : ∀ g u v, Valid u → Valid v → Valid (O.preGroup g u v)
  preGroup_denote : ∀ g u v, Valid u → Valid v →
    denote (O.preGroup g u v) = {x ∈ denote u | ∃ y ∈ denote v, groupEdge g x y}
  succGroup_valid : ∀ g u v, Valid u → Valid v → Valid (O.succGroup g u v)
  succGroup_denote : ∀ g u v, Valid u → Valid v →
    denote (O.succGroup g u v) = {y ∈ denote v | ∃ x ∈ denote u, groupEdge g x y}
  preSat_valid : ∀ C X, Valid C → Valid X → Valid (O.preSat C X)
  preSat_denote : ∀ C X, Valid C → Valid X →
    denote (O.preSat C X) = {x | G.PreReach (denote C) (denote X) x}

end MercLib.ParityGame
