import MercLib.Algorithms.Sigref.TopoSort

/-!
# Tests for `MercLib.Algorithms.Sigref.TopoSort`

Runs `topoSort` on small graphs and checks the result against an independent computation: an order
is returned exactly when the graph has no cycle, and it lists every state once, after all its
successors.
-/

namespace MercLibTest.TopoSort

open MercLib.Sigref.Topo

/-- A graph on `Fin n` from adjacency lists. -/
def graph {n : ℕ} (adj : List (List (Fin n))) : Fin n → List (Fin n) := fun s => adj.getD s []

/-- Some state reaches itself by a non-empty path, by `n` rounds of relaxation. -/
def cyclic {n : ℕ} (succ : Fin n → List (Fin n)) : Bool :=
  let paths := (List.range n).foldl
    (fun (r : Fin n → List (Fin n)) _ u => (r u ++ (r u).flatMap succ).dedup) succ
  (List.finRange n).any fun u => (paths u).contains u

/-- `order` lists every state once, after all its successors. -/
def isOrder {n : ℕ} (succ : Fin n → List (Fin n)) (order : List (Fin n)) : Bool :=
  order.length == n && decide order.Nodup &&
    (List.finRange n).all fun u => (succ u).all fun v => order.idxOf v < order.idxOf u

/-- The result on `succ` is right. -/
def check {n : ℕ} (succ : Fin n → List (Fin n)) : Bool :=
  match topoSort succ with
  | some order => !cyclic succ && isOrder succ order
  | none => cyclic succ

/-! ## Examples: a diamond, a cycle, a self-loop, a duplicate edge and the empty graph -/

#guard topoSort (n := 4) (graph [[1, 2], [3], [3], []]) == some [3, 2, 1, 0]
#guard topoSort (n := 4) (graph [[1], [2], [0], []]) == none
#guard topoSort (n := 2) (graph [[], [1]]) == none
#guard topoSort (n := 2) (graph [[1, 1], []]) == some [1, 0]
#guard topoSort (n := 0) (graph []) == some []

/-! ## All graphs on three states -/

/-- The graph on three states whose edges `u → v` are the bits `3 * u + v` of `k`. -/
def ofBits (k : ℕ) : Fin 3 → List (Fin 3) := fun u =>
  (List.finRange 3).filter fun v => k.testBit (3 * u + v)

#guard (List.range 512).all fun k => check (ofBits k)
-- 25 of them are acyclic, the number of labelled acyclic digraphs on three vertices
#guard ((List.range 512).filter fun k => (topoSort (ofBits k)).isSome).length == 25

end MercLibTest.TopoSort
