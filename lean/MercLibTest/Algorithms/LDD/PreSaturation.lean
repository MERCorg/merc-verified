import MercLib.Algorithms.LDD.PreSaturation
import MercLibTest.Algorithms.LDD.Operations
import MercLibTest.Algorithms.LDD.Reachability

/-!
# Tests for `Ldd.predecessors` and `MercLib.Algorithms.LDD.PreSaturation`

Compares `Ldd.predecessors` and `Ldd.saturatePre` on small models against explicit vector-by-vector
predecessors and fixed-point backward reachability, including cases where `X ⊄ C` and where an
event at a lower position depends on the constraint of the child.
-/

namespace MercLibTest.LDD

open MercLib.LDD MercLib.LDD.Ldd

/-- Explicit predecessors of `X` in universe `U` under relation `R` with meta description `m`. -/
def preList (m : List Access) (X R U : List (List ℕ)) : List (List ℕ) :=
  U.filter fun x => R.any fun t => match applyB m t x with
    | some y => y ∈ X
    | none => false

/-- Explicit predecessors of `X` in `C` under event `e`. -/
def preEvent (e : Event ℕ) (R : List (List ℕ)) (C X : List (List ℕ)) : List (List ℕ) :=
  preList (e.metaAt 0) X R C

/-- Explicit constrained backward reachability `μY. X ∪ (C ∩ pre(Y))`, within `fuel` rounds. -/
def preSatList : ℕ → List (Event ℕ × List (List ℕ)) → List (List ℕ) → List (List ℕ) →
    List (List ℕ)
  | 0, _, _, X => X
  | fuel + 1, E, C, X =>
    let Y := (X ++ E.flatMap fun (e, R) => preEvent e R C X).dedup
    if Y.length = X.length then X else preSatList fuel E C Y

/-! ## `Ldd.predecessors` across all access modes -/

def U₃ : List (List ℕ) :=
  [[0, 0, 0], [0, 1, 2], [0, 2, 2], [1, 0, 0], [1, 1, 2], [2, 1, 2], [3, 1, 2]]
def X₃ : List (List ℕ) := [[0, 1, 2], [1, 2, 2], [3, 1, 0]]

#guard predecessors [] (ofList X₃) one (ofList U₃) == ofList (preList [] X₃ [[]] U₃)
#guard predecessors [] (ofList X₃) zero (ofList U₃) == zero
#guard predecessors [.skip, .read, .write] (ofList X₃) (ofList [[1, 2], [1, 0]]) (ofList U₃) ==
  ofList (preList [.skip, .read, .write] X₃ [[1, 2], [1, 0]] U₃)
#guard predecessors [.readWrite, .skip, .read] (ofList X₃) (ofList [[0, 3, 0], [2, 0, 2]])
  (ofList U₃) == ofList (preList [.readWrite, .skip, .read] X₃ [[0, 3, 0], [2, 0, 2]] U₃)
#guard predecessors [.write, .readWrite] (ofList X₃) (ofList [[0, 1, 1], [1, 1, 2]]) (ofList U₃) ==
  ofList (preList [.write, .readWrite] X₃ [[0, 1, 1], [1, 1, 2]] U₃)

/-! ## Constrained saturation: child constraint matters, `eTop` triggers re-saturation, and `X ⊄ C`

Two positions:
- `eLower` (`top = 1`) moves position 1 from `0 → 1` and `1 → 2` (leaving position 0 unchanged).
- `eTop` (`top = 0`) moves `(1, 1) → (0, 1)`.
Target `X = {(0, 2), (2, 2)}` (note `(2, 2) ∉ C`).
Constraint `C = {(0, 0), (0, 1), (1, 0), (1, 1)}`:
- Under `v = 0`, `C↓0 = {0, 1}`, so `eLower` pulls `(0, 1)` and `(0, 0)` from `(0, 2)`.
- Then `eTop` fires backward from `(0, 1)` to pull `(1, 1)`, and re-saturating below pulls `(1, 0)`
  via `eLower` under `C↓1 = {0, 1}`.
- Under `v = 2`, `2 ∉ C`, so `(2, 2)` is preserved untouched and `(2, 1)` is NOT added.
- If `(0, 1)` is omitted from `C`, then `(0, 0)`, `(1, 1)` and `(1, 0)` are all blocked. -/

def eLower : Event ℕ × List (List ℕ) :=
  ({ top := 1, access := [.readWrite], rel := zero }, [[0, 1], [1, 2]])
def eTop : Event ℕ × List (List ℕ) :=
  ({ top := 0, access := [.readWrite, .read], rel := zero }, [[1, 0, 1]])

def C_unblocked : List (List ℕ) := [[0, 0], [0, 1], [1, 0], [1, 1]]
def C_blocked : List (List ℕ) := [[0, 0], [1, 0], [1, 1]]
def X_target : List (List ℕ) := [[0, 2], [2, 2]]

#guard saturatePre (events [eLower, eTop]) 2 0 (ofList C_unblocked) (ofList X_target) ==
  ofList (preSatList 20 [eLower, eTop] C_unblocked X_target)
#guard saturatePre (events [eTop, eLower]) 2 0 (ofList C_unblocked) (ofList X_target) ==
  ofList [[0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [2, 2]]
-- Blocking intermediate `(0, 1)` prevents `(0, 0)`, `(1, 1)` and `(1, 0)` from reaching `(0, 2)`.
#guard saturatePre (events [eLower, eTop]) 2 0 (ofList C_blocked) (ofList X_target) ==
  ofList [[0, 2], [2, 2]]
-- Empty target or empty constraint.
#guard saturatePre (events [eLower, eTop]) 2 0 (ofList C_unblocked) zero == zero
#guard saturatePre (events [eLower, eTop]) 2 0 zero (ofList X_target) == ofList X_target

/-! ## Non-vacuity of `PredecessorsCorrect` and `SaturatePreCorrect` hypotheses -/

example :
    let m : List Access := [.readWrite]
    let X : Ldd ℕ := Ldd.node 1 Ldd.one Ldd.zero
    let U : Ldd ℕ := Ldd.node 0 Ldd.one Ldd.zero
    let R : Ldd ℕ := Ldd.node 0 (Ldd.node 1 Ldd.one Ldd.zero) Ldd.zero
    let e : Event ℕ := ⟨0, m, R⟩
    m.length ≤ 1 ∧ X.WellFormed 1 ∧ U.WellFormed 1 ∧ R.WellFormed (relWidth m) ∧
      e.WellFormed 1 := by
  simp [Ldd.WellFormed, Ldd.HeadAbove, relWidth, Access.width, Event.WellFormed]

/-! ## Three counters backward under a partial constraint -/

def C_counters : List (List ℕ) := expected₂.filter fun v => v[1]! ≠ 2
def X_counters : List (List ℕ) := [[3, 3, 3], [0, 2, 0]]

#guard saturatePre (events counters) 3 0 (ofList C_counters) (ofList X_counters) ==
  ofList (preSatList 100 counters C_counters X_counters)
#guard saturatePre (events counters.reverse) 3 0 (ofList C_counters) (ofList X_counters) ==
  ofList (preSatList 100 counters C_counters X_counters)

end MercLibTest.LDD
