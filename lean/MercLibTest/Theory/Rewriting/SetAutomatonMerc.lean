import MercLib.Theory.Rewriting.SetAutomatonMerc
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Group.Multiset

/-!
# Tests for `MercLib.Theory.Rewriting.SetAutomatonMerc`

Concrete instances that satisfy the hypotheses of the three claims, and counterexamples showing that
the conclusions fail without the hypotheses that matter: a symbol that occurs in a pattern, an empty
pattern set, matching by name only, running on an open term directly, and filling variables with a
symbol of the patterns.
-/

namespace MercLibTest.SetAutomatonMerc

open MercLib.SetAutomaton

/-- `k` binary, `g` unary, `a`, `b` constants; `h` (binary), `u` and `v` (constants) occur in no
pattern below. -/
inductive Sym | k | g | a | b | h | u | v
  deriving DecidableEq

/-- The arities. -/
def ar : Sym → ℕ
  | .k => 2
  | .g => 1
  | .h => 2
  | _ => 0

def syms : List Sym := [.k, .g, .a, .b, .h, .u, .v]

abbrev ω : Pat Sym := .omega
abbrev k (x y : Pat Sym) : Pat Sym := .app .k [x, y]
abbrev g (x : Pat Sym) : Pat Sym := .app .g [x]
abbrev a : Pat Sym := .app .a []
abbrev b : Pat Sym := .app .b []

/-- A state labelling: the least position of the obligations of the root goals. -/
def L {F : Type} [DecidableEq F] (s : State F) : Position :=
  ((s.filter fun g => g.announcement.pos = []).biUnion fun g =>
    pos g.obligations).sort (· ≤ ·) |>.headD []

/-- Evaluate from `(s, p)` with the transition function `d`: the matches announced and the
positions inspected. -/
def run {F : Type} [DecidableEq F] (ar : F → ℕ)
    (d : State F → Position → F → Finset (Config F)) (t : Pat F) :
    ℕ → State F → Position → Multiset (At F) × Multiset Position
  | 0, _, _ => (0, 0)
  | fuel + 1, s, p =>
    match headAt t (p ++ L s) with
    | none => (0, 0)
    | some h =>
      let here := ((eta ar s (L s) h).val.map fun b => ⟨b.pat, p ++ b.pos⟩, {p ++ L s})
      here + (d s (L s) h).sum fun n => run ar d t fuel n.state (p ++ n.pos)

/-- The matches announced on `t`. -/
def announced {F : Type} [DecidableEq F] (ar : F → ℕ) (Ls : Finset (Pat F)) (t : Pat F) :
    Multiset (At F) :=
  (run ar (delta ar Ls) t 64 (initial Ls) []).1

/-- The matches announced on `t` with merc's partition. -/
def announcedMerc {F : Type} [DecidableEq F] (ar : F → ℕ) (Ls : Finset (Pat F)) (t : Pat F) :
    Multiset (At F) :=
  (run ar (deltaBy (MercDepends ar Ls) ar Ls) t 64 (initial Ls) []).1

/-- `Pat.Matches`, computed directly. -/
def matches? {F : Type} [DecidableEq F] (l t : Pat F) (p : Position) : Bool :=
  l.domList.all fun p' => match l.at p' with
    | some l' => l' == .omega || (t.at (p ++ p')).bind Pat.hd == l'.hd
    | none => true

/-- `Pat.MatchesArity`, computed directly. -/
def matchesAr? {F : Type} [DecidableEq F] (l t : Pat F) (p : Position) : Bool :=
  l.domList.all fun p' => match l.at p' with
    | some l' => l' == .omega || (t.at (p ++ p')).bind Pat.hdAr == l'.hdAr
    | none => true

/-- The expected matches: all pairs of a pattern and a position of `t` that match. -/
def expected {F : Type} [DecidableEq F] (Ls : Finset (Pat F)) (t : Pat F) : Finset (At F) :=
  Ls.biUnion fun l => (t.dom.filter fun p => matches? l t p).image fun p => ⟨l, p⟩

/-- The states reachable in at most `n` transitions, over the symbols `syms`. -/
def reach (Ls : Finset (Pat Sym)) : ℕ → Finset (State Sym)
  | 0 => {initial Ls}
  | n + 1 => let S := reach Ls n
    S ∪ S.biUnion fun s => syms.toFinset.biUnion fun f => (delta ar Ls s (L s) f).image Config.state

/-- The states reachable in at most `n` transitions with merc's partition, over the symbols
`syms`. -/
def reachMerc (Ls : Finset (Pat Sym)) : ℕ → Finset (State Sym)
  | 0 => {initial Ls}
  | n + 1 => let S := reachMerc Ls n
    S ∪ S.biUnion fun s => syms.toFinset.biUnion fun f =>
      (deltaBy (MercDepends ar Ls) ar Ls s (L s) f).image Config.state

/-- The conclusion of `UnknownSymbolDelta` for `s`, `u` and `f`. -/
def unknownOk (Ls : Finset (Pat Sym)) (s : State Sym) (stand f : Sym) : Bool :=
  delta ar Ls s (L s) f == delta ar Ls s (L s) stand ∪ argumentStates ar Ls (L s) f &&
    eta ar s (L s) f == ∅

/-- The conclusion of `UnknownSymbolDeltaMerc` for `s`, `u` and `f`. -/
def unknownMercOk (Ls : Finset (Pat Sym)) (s : State Sym) (stand f : Sym) : Bool :=
  deltaBy (MercDepends ar Ls) ar Ls s (L s) f ==
      deltaBy (MercDepends ar Ls) ar Ls s (L s) stand ∪ argumentStates ar Ls (L s) f &&
    eta ar s (L s) f == ∅

def Ls₁ : Finset (Pat Sym) := {k a b, k ω b, g (k ω a)}

/-! ### `UnknownSymbolDelta` -/

-- The hypotheses hold together: `h` (binary) and `v` (constant) occur in no pattern, `u` is a
-- stand-in of arity zero, and the reachable states are non-trivial.
-- `reach Ls₁ 3` and `reachMerc Ls₁ 3` are all the reachable states: one more step adds none.
#guard (reach Ls₁ 3).card > 3
#guard reach Ls₁ 4 = reach Ls₁ 3
#guard reachMerc Ls₁ 4 = reachMerc Ls₁ 3
#guard reachMerc Ls₁ 3 ≠ reach Ls₁ 3
#guard decide (∀ s ∈ reach Ls₁ 3, unknownOk Ls₁ s .u .h ∧ unknownOk Ls₁ s .u .v)
#guard decide (∀ s ∈ reachMerc Ls₁ 3, unknownMercOk Ls₁ s .u .h ∧ unknownMercOk Ls₁ s .u .v)

-- A symbol of the patterns is not covered: `k` at the root reduces goals, which `u` does not.
#guard !unknownOk Ls₁ (initial Ls₁) .u .k
-- The empty pattern set: `δ(s₀, h)` is empty, but the argument states are not.
#guard !unknownOk ∅ (initial ∅) .u .h

/-! ### `RankedCorrect` -/

/-- Names, used with any number of arguments. -/
inductive Nm | g | a | b
  deriving DecidableEq

abbrev gN (xs : List (Pat Nm)) : Pat Nm := .app .g xs
abbrev aN : Pat Nm := .app .a []
abbrev bN : Pat Nm := .app .b []

def LsN : Finset (Pat Nm) := {gN [.omega]}

-- Name-only matching (`Pat.Matches`) accepts `g(ω)` at `g(a, b)`; matching names and arities
-- does not, and neither does the automaton over the ranked alphabet.
#guard matches? (gN [.omega]) (gN [aN, bN]) []
#guard !matchesAr? (gN [.omega]) (gN [aN, bN]) []
#guard announced Prod.snd (LsN.image Pat.rank) (gN [aN, bN]).rank = 0
#guard announcedMerc Prod.snd (LsN.image Pat.rank) (gN [aN, bN]).rank = 0
-- With one argument the pattern matches, at the root and below.
#guard announced Prod.snd (LsN.image Pat.rank) (gN [gN [aN]]).rank =
  {⟨(gN [.omega]).rank, []⟩, ⟨(gN [.omega]).rank, [1]⟩}
#guard announcedMerc Prod.snd (LsN.image Pat.rank) (gN [gN [aN]]).rank =
  {⟨(gN [.omega]).rank, []⟩, ⟨(gN [.omega]).rank, [1]⟩}

/-! ### `OpenCorrect` -/

def Ls₂ : Finset (Pat Sym) := {k a b, k ω b}

-- On the open term `k(ω, b)` the automaton inspects position 1 first and stops at the variable,
-- so the match of `k(ω, b)` at the root is lost; with the variable replaced by `v` it is found.
#guard L (initial Ls₂) = []
#guard expected Ls₂ (k ω b) = {⟨k ω b, []⟩}
#guard announced ar Ls₂ (k ω b) = 0
#guard announced ar Ls₂ ((k ω b).fill .v) = (expected Ls₂ (k ω b)).val
#guard announcedMerc ar Ls₂ ((k ω b).fill .v) = (expected Ls₂ (k ω b)).val
-- Filling with a symbol of the patterns announces a match that the open term does not have.
#guard announced ar Ls₂ ((k ω b).fill .a) = {⟨k a b, []⟩, ⟨k ω b, []⟩}

end MercLibTest.SetAutomatonMerc
