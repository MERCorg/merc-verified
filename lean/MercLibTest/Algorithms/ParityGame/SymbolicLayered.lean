import MercLib.Algorithms.ParityGame.VerifyStrategy
import MercLibTest.Algorithms.ParityGame.ZielonkaSymbolic

/-!
# Tests for `SymbolicSets`, `SymbolicAttractor`, `LayerTree`, `ZielonkaLayered` and `VerifyStrategy`

Instantiates `SetOps` on `Finset (Fin n)` (both 1-group and 2-group games) and tests all three
attractor variants, `chainLayers`, `LayerTree.visit`, `zielonkaLayered` and `verifyStrategy`.
-/

namespace MercLibTest.SymbolicLayered

open MercLib.ParityGame
open MercLibTest.ZielonkaSymbolic (g₁ g₂ g₃ mk)

/-- Executable `SetOps` on `Finset (Fin n)` with `k` explicit transition-group edge predicates. -/
def finsetGroupOps {n k : ℕ} (owner : Fin n → Player) (prio : Fin n → ℕ)
    (groups : Fin k → Fin n → Fin n → Bool) : SetOps (Finset (Fin n)) where
  decEq := inferInstance
  card := Finset.card
  empty := ∅
  union := (· ∪ ·)
  inter := (· ∩ ·)
  diff := (· \ ·)
  allVertices := Finset.univ
  playerSet α := Finset.univ.filter (fun v => owner v = α)
  prios := ((List.finRange n).map prio).dedup.map fun c =>
    (c, Finset.univ.filter fun v => prio v = c)
  numGroups := k
  preGroup g u v := u.filter fun x => ∃ y ∈ v, groups g x y
  succGroup g u v := v.filter fun y => ∃ x ∈ u, groups g x y
  preSat C X := Id.run do
    let mut S := X
    let mut prev := ∅
    let mut first := true
    while first || S ≠ prev do
      first := false
      prev := S
      let preS := C.filter fun x => ∃ g : Fin k, ∃ y ∈ S, groups g x y
      S := S ∪ preS
    return S

/-- Single-group `SetOps` from a `Game (Fin n)` with decidable edges. -/
def finsetOps {n : ℕ} (G : Game (Fin n)) [DecidableRel G.edge] : SetOps (Finset (Fin n)) :=
  finsetGroupOps G.owner G.prio (k := 1) (fun _ v w => decide (G.edge v w))

/-! ## Agreement on `g₁`, `g₂`, `g₃` across all three attractor algorithms -/

def ops₁ := finsetOps g₁
def ops₂ := finsetOps g₂
def ops₃ := finsetOps g₃

#guard (attrFrontier ops₃ Finset.univ .zero {0} ∅).1 == {0, 2}
#guard (attrChaining ops₃ Finset.univ .zero {0} ∅).1 == {0, 2}
#guard (attrSaturation ops₃ Finset.univ .zero {0} ∅).1 == {0, 2}

#guard (attrFrontier ops₃ Finset.univ .one {1} ∅).1 == {1, 3}
#guard (attrChaining ops₃ Finset.univ .one {1} ∅).1 == {1, 3}
#guard (attrSaturation ops₃ Finset.univ .one {1} ∅).1 == {1, 3}

#guard (zielonkaLayered ops₁ .frontier).win .zero == Finset.univ
#guard (zielonkaLayered ops₁ .chaining).win .zero == Finset.univ
#guard (zielonkaLayered ops₁ .saturation).win .zero == Finset.univ

#guard (zielonkaLayered ops₂ .frontier).win .one == Finset.univ
#guard (zielonkaLayered ops₂ .chaining).win .one == Finset.univ
#guard (zielonkaLayered ops₂ .saturation).win .one == Finset.univ

#guard (zielonkaLayered ops₃ .frontier).win .zero == {0, 2}
#guard (zielonkaLayered ops₃ .chaining).win .zero == {0, 2}
#guard (zielonkaLayered ops₃ .saturation).win .zero == {0, 2}
#guard (zielonkaLayered ops₃ .saturation).win .one == {1, 3}

/-! ## Multi-group game (`k = 2`) exercising chaining and `chainLayers`

Chain `4 → 3 → 2 → 1 → 0` with loop `0 → 0` (prio 2) and trap `5 → 5` (prio 1);
`4` and `2` also have an edge to `5` (which Even avoids). Group 0 has even-source edges,
group 1 has odd-source edges. -/

def ownerMG (v : Fin 6) : Player := if v = 1 || v = 3 || v = 5 then .one else .zero
def prioMG (v : Fin 6) : ℕ := if v = 0 then 2 else if v = 5 then 1 else 0
def groupMG (g : Fin 2) (v w : Fin 6) : Bool :=
  if g = 0 then
    (v = 0 && w = 0) || (v = 2 && (w = 1 || w = 5)) || (v = 4 && (w = 3 || w = 5))
  else
    (v = 1 && w = 0) || (v = 3 && w = 2) || (v = 5 && w = 5)

def opsMG := finsetGroupOps ownerMG prioMG groupMG

#guard (attrFrontier opsMG Finset.univ .zero {0} ∅).1 == {0, 1, 2, 3, 4}
#guard (attrChaining opsMG Finset.univ .zero {0} ∅).1 == {0, 1, 2, 3, 4}
#guard (attrSaturation opsMG Finset.univ .zero {0} ∅).1 == {0, 1, 2, 3, 4}

#guard (zielonkaLayered opsMG .frontier).win .zero == {0, 1, 2, 3, 4}
#guard (zielonkaLayered opsMG .chaining).win .zero == {0, 1, 2, 3, 4}
#guard (zielonkaLayered opsMG .saturation).win .zero == {0, 1, 2, 3, 4}
#guard (zielonkaLayered opsMG .saturation).win .one == {5}

/-! ## `LayerTree` matches explicit ordered-pair semantics -/

def samplePiece : List (Finset (Fin 6)) := [{0}, {1}, {2}, {3}, {4}]
def sampleTree := LayerTree.build opsMG (opsMG.playerSet .zero) samplePiece 0

def pairsCover (pairs : List (Finset (Fin 6) × Finset (Fin 6))) (x y : Fin 6) : Bool :=
  pairs.any fun (s, t) => x ∈ s && y ∈ t

def explicitPieceMove (owned : Finset (Fin 6)) (piece : List (Finset (Fin 6)))
    (u : Finset (Fin 6)) (v : Option (Finset (Fin 6))) (x y : Fin 6) : Bool :=
  (x ∈ u) && (match v with | some v₀ => y ∈ v₀ | none => true) && (x ∈ owned) &&
    (List.range piece.length).any fun i =>
      (List.range i).any fun j => x ∈ piece[i]! && y ∈ piece[j]!

#guard (List.finRange 6).all fun x => (List.finRange 6).all fun y =>
  pairsCover (LayerTree.visit opsMG sampleTree {2, 4} (some {0, 1, 3})) x y ==
    explicitPieceMove (opsMG.playerSet .zero) samplePiece {2, 4} (some {0, 1, 3}) x y

#guard (List.finRange 6).all fun x => (List.finRange 6).all fun y =>
  pairsCover (LayerTree.visit opsMG sampleTree Finset.univ none) x y ==
    explicitPieceMove (opsMG.playerSet .zero) samplePiece Finset.univ none x y

/-! ## `verifyStrategy`: accepts valid layered strategies, rejects unsound ones -/

-- Valid strategies produced by `zielonkaLayered` are accepted for both players.
#guard verifyStrategy ops₁ .frontier .zero ((zielonkaLayered ops₁ .frontier).win .zero)
    ((zielonkaLayered ops₁ .frontier).pieces .zero) == true
#guard verifyStrategy ops₃ .chaining .zero ((zielonkaLayered ops₃ .chaining).win .zero)
    ((zielonkaLayered ops₃ .chaining).pieces .zero) == true
#guard verifyStrategy ops₃ .saturation .one ((zielonkaLayered ops₃ .saturation).win .one)
    ((zielonkaLayered ops₃ .saturation).pieces .one) == true
#guard verifyStrategy opsMG .saturation .zero ((zielonkaLayered opsMG .saturation).win .zero)
    ((zielonkaLayered opsMG .saturation).pieces .zero) == true
#guard verifyStrategy opsMG .saturation .one ((zielonkaLayered opsMG .saturation).win .one)
    ((zielonkaLayered opsMG .saturation).pieces .one) == true

-- Empty strategy is rejected when `W` contains an owned vertex.
#guard verifyStrategy ops₃ .frontier .zero {0, 2} [] == false

-- Overly permissive strategy `[[univ, univ]]` allows `2 → 1` (losing for Even), so it is rejected!
#guard verifyStrategy ops₃ .frontier .zero {0, 2} [[Finset.univ, Finset.univ]] == false

-- Non-closed subset `W = {2}` of Even's winning region `{0, 2}` is rejected (moves escape to `0`).
#guard verifyStrategy ops₃ .frontier .zero {2}
    ((zielonkaLayered ops₃ .frontier).pieces .zero) == false

-- Necessity of `Disjoint pulled frontier₀` in `ChainLayersCorrect`: when `pulled = frontier₀ = {0}`
-- on a game with no self-loop at `0` (`g₂`: `0 → 1 → 0`), `chainLayers` stops immediately and
-- returns `[]`, failing to partition `pulled`.
#guard chainLayers ops₂ {0} {0} == []

/-! ## Non-vacuity of `SetModel`: a checked `SetModel` witness on the 1-vertex self-loop game -/

private def unitGame : Game Unit where
  owner _ := .zero
  edge _ _ := True
  prio _ := 0
  total _ := ⟨(), trivial⟩

private def unitOps : SetOps (Finset Unit) where
  decEq := inferInstance
  card := Finset.card
  empty := ∅
  union := (· ∪ ·)
  inter := (· ∩ ·)
  diff := (· \ ·)
  allVertices := Finset.univ
  playerSet α := match α with | .zero => Finset.univ | .one => ∅
  prios := [(0, Finset.univ)]
  numGroups := 1
  preGroup _ u v := if v.Nonempty then u else ∅
  succGroup _ u v := if u.Nonempty then v else ∅
  preSat C X := if X.Nonempty then X ∪ C else ∅

/-- Checked `SetModel` witness certifying that the 25 `SetModel` fields are jointly satisfiable. -/
example : Nonempty (SetModel Unit unitGame unitOps) := ⟨{
  denote := fun s => (s : Set Unit)
  Valid := fun _ => True
  denote_finite := fun s _ => s.finite_toSet
  ext := fun _ _ _ _ => Finset.coe_inj.symm
  card_eq := fun s _ => (Set.ncard_coe_finset s).symm
  empty_valid := trivial
  empty_denote := by simp [unitOps]
  union_valid := fun _ _ _ _ => trivial
  union_denote := fun _ _ _ _ => by simp [unitOps]
  inter_valid := fun _ _ _ _ => trivial
  inter_denote := fun _ _ _ _ => by simp [unitOps]
  diff_valid := fun _ _ _ _ => trivial
  diff_denote := fun _ _ _ _ => by simp [unitOps]
  allVertices_valid := trivial
  allVertices_denote := by ext ⟨⟩; simp [unitOps]
  playerSet_valid := fun _ => trivial
  playerSet_denote := fun α => by cases α <;> (ext ⟨⟩; simp [unitOps, unitGame])
  prios_valid := fun _ _ => trivial
  prios_denote := fun p hp => by
    simp only [unitOps, List.mem_singleton] at hp
    subst hp
    ext ⟨⟩
    simp [unitGame]
  prios_cover := fun _ => ⟨(0, Finset.univ), by simp [unitOps], rfl⟩
  groupEdge := fun _ _ _ => True
  edge_eq := fun _ _ => by
    simp only [unitGame, true_iff]
    exact ⟨⟨0, Nat.zero_lt_one⟩, trivial⟩
  preGroup_valid := fun _ _ _ _ _ => trivial
  preGroup_denote := fun _ u v _ _ => by
    by_cases hv : v.Nonempty
    · obtain ⟨y, hy⟩ := hv
      ext x
      simp only [unitOps, show v.Nonempty from ⟨y, hy⟩, ↓reduceIte, Finset.mem_coe,
        Set.mem_ofPred_eq, and_true]
      exact ⟨fun hx => ⟨hx, y, hy⟩, fun h => h.1⟩
    · ext x
      simp only [unitOps, hv, ↓reduceIte, Finset.coe_empty, Set.mem_empty_iff_false,
        Set.mem_ofPred_eq, and_true, false_iff, not_and, not_exists]
      intro _ y hy
      exact hv ⟨y, hy⟩
  succGroup_valid := fun _ _ _ _ _ => trivial
  succGroup_denote := fun _ u v _ _ => by
    by_cases hu : u.Nonempty
    · obtain ⟨x, hx⟩ := hu
      ext y
      simp only [unitOps, show u.Nonempty from ⟨x, hx⟩, ↓reduceIte, Finset.mem_coe,
        Set.mem_ofPred_eq, and_true]
      exact ⟨fun hy => ⟨hy, x, hx⟩, fun h => h.1⟩
    · ext y
      simp only [unitOps, hu, ↓reduceIte, Finset.coe_empty, Set.mem_empty_iff_false,
        Set.mem_ofPred_eq, and_true, false_iff, not_and, not_exists]
      intro _ x hx
      exact hu ⟨x, hx⟩
  preSat_valid := fun _ _ _ _ => trivial
  preSat_denote := fun C X _ _ => by
    by_cases hX : X.Nonempty
    · obtain ⟨y, hy⟩ := hX
      ext x
      simp only [unitOps, show X.Nonempty from ⟨y, hy⟩, ↓reduceIte, Finset.coe_union, Set.mem_union,
        Finset.mem_coe, Set.mem_ofPred_eq]
      constructor
      · rintro (hx | hx)
        · exact Game.PreReach.base hx
        · exact Game.PreReach.step hx trivial (Game.PreReach.base hy)
      · intro h
        cases h with
        | base hx => exact Or.inl hx
        | step hx _ _ => exact Or.inr hx
    · ext x
      simp only [unitOps, hX, ↓reduceIte, Finset.coe_empty, Set.mem_empty_iff_false,
        Set.mem_ofPred_eq, false_iff]
      intro h
      induction h with
      | base hx => exact hX ⟨_, hx⟩
      | step _ _ _ ih => exact ih
}⟩

end MercLibTest.SymbolicLayered
