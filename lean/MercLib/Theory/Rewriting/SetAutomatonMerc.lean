module

public import MercLib.Theory.Rewriting.SetAutomatonPartition

@[expose] public section

/-!
# The set automaton as merc runs it

An extension of `MercLib.Theory.Rewriting.SetAutomaton` and
`MercLib.Theory.Rewriting.SetAutomatonPartition`, which formalise [Erkens2021]; nothing here
changes those modules. The paper works over a fixed ranked alphabet and closed terms. merc departs
from that setting in three ways, and each claim below states that the departure still computes
what the paper's automaton computes.

1. **Symbols that occur in no pattern.** merc builds transitions only for the symbols of the rules.
   For every other symbol it uses one transition per state, derived from a stand-in symbol of arity
   zero, and it starts each argument of the unknown symbol in the initial state. `UnknownSymbolDelta`
   (for the paper's partition) and `UnknownSymbolDeltaMerc` (for merc's partition) state that this
   is `δ(s, f)` of the paper: the `f`-derivative of a state is the derivative for the stand-in plus,
   for every argument `i` of `f`, the initial state at `L(s).i`; and `η(s, f)` is empty.
2. **Symbols are compared by name and arity.** A function symbol of merc can occur in a term with
   different numbers of arguments (untyped terms, or a symbol of a function sort that is also used
   unapplied). merc keys its transitions by the symbol, records the one arity with which the rules
   use it, and takes a transition only when the number of arguments agrees; a symbol applied to
   another number of arguments is handled as a symbol that occurs in no pattern. `RankedCorrect` states that running the paper's automaton over the alphabet of pairs
   `(name, arity)` finds exactly the matches in which every inspected head agrees in name and in
   number of arguments (`Pat.MatchesArity`).
3. **Open subject terms.** merc rewrites terms with variables, while Theorem 1 of the paper is for
   closed terms. merc treats a variable at a state label like a symbol that occurs in no pattern
   and has no arguments. `OpenCorrect` states that running the automaton on the term with every
   variable replaced by such a constant finds exactly the matches of the patterns in the open term.

## Main definitions

- `NotInPatterns`: a symbol that occurs in none of the patterns.
- `argumentStates`: the initial state at every argument position of the label.
- `Pat.hdAr`, `Pat.MatchesArity`, `Pat.rank`: heads with their number of arguments, matching that
  compares them, and the translation to the alphabet of pairs `(name, arity)`.
- `Pat.fill`: replace every variable `ω` of a term by a constant.

## Main claims

- `UnknownSymbolDelta`, `UnknownSymbolDeltaMerc`: the transitions for a symbol outside the patterns.
- `RankedCorrect`, `RankedCorrectMerc`: correctness over names compared together with their arities.
- `OpenCorrect`, `OpenCorrectMerc`: correctness for open subject terms.

## References

* [R. Erkens and J. F. Groote, *A Set Automaton to Locate All Pattern Matches in a Term*][Erkens2021]
-/

namespace MercLib.SetAutomaton

variable {F : Type} [DecidableEq F]

/-! ## Symbols that occur in no pattern -/

/-- `f` occurs in none of the patterns `Ls`: no subpattern has head `f`. -/
def NotInPatterns (Ls : Finset (Pat F)) (f : F) : Prop :=
  ∀ l ∈ Ls, ∀ p ∈ l.dom, (l.at p).bind Pat.hd ≠ some f

/-- The initial state at every argument position `l.i` of a symbol `f` observed at label `l`. -/
def argumentStates (ar : F → ℕ) (Ls : Finset (Pat F)) (l : Position) (f : F) :
    Finset (State F × Position) :=
  ((Finset.range (ar f)).image (· + 1)).image fun i => (initial Ls, l ++ [i])

/-- **The transitions for a symbol that occurs in no pattern.** For patterns other than `ω` that
respect the arities, a non-empty pattern set and an admissible state labelling: for every reachable
state `s`, every stand-in `u` of arity zero that occurs in no pattern, and every symbol `f` that
occurs in no pattern, `δ(s, f)` is `δ(s, u)` together with the initial state at `L(s).i` for every
argument `i` of `f`, and `η(s, f)` is empty. -/
def UnknownSymbolDelta (ar : F → ℕ) (Ls : Finset (Pat F)) (L : State F → Position) : Prop :=
  Admissible ar Ls L → Ls.Nonempty → (∀ l ∈ Ls, l ≠ .omega ∧ l.WF ar) →
    ∀ s u f, Reachable ar Ls L s → NotInPatterns Ls u → ar u = 0 → NotInPatterns Ls f →
      delta ar Ls s (L s) f = delta ar Ls s (L s) u ∪ argumentStates ar Ls (L s) f ∧
        eta ar s (L s) f = ∅

/-- **The transitions for a symbol that occurs in no pattern, with merc's partition.** As
`UnknownSymbolDelta`, for the automaton that partitions derivatives with `MercDepends`. -/
def UnknownSymbolDeltaMerc (ar : F → ℕ) (Ls : Finset (Pat F)) (L : State F → Position) : Prop :=
  AdmissibleBy (MercDepends ar Ls) ar Ls L → Ls.Nonempty → (∀ l ∈ Ls, l ≠ .omega ∧ l.WF ar) →
    ∀ s u f, ReachableBy (MercDepends ar Ls) ar Ls L s → NotInPatterns Ls u → ar u = 0 →
      NotInPatterns Ls f →
      deltaBy (MercDepends ar Ls) ar Ls s (L s) f =
          deltaBy (MercDepends ar Ls) ar Ls s (L s) u ∪ argumentStates ar Ls (L s) f ∧
        eta ar s (L s) f = ∅

/-! ## Symbols compared by name and arity -/

namespace Pat

variable {N : Type} [DecidableEq N]

/-- The head symbol together with its number of arguments; the variable `ω` has none. -/
def hdAr : Pat N → Option (N × ℕ)
  | .omega => none
  | .app f args => some (f, args.length)

/-- `ℓ` matches `t` at position `p` when symbols are compared by name and number of arguments:
for all `p' ∈ D(ℓ)` with `ℓ[p'] ≠ ω`, the heads of `t[p.p']` and `ℓ[p']` agree in both. This is
`Pat.Matches` with `hdAr` in place of `hd`. -/
def MatchesArity (l t : Pat N) (p : Position) : Prop :=
  ∀ p' ∈ l.dom, ∀ l', l.at p' = some l' → l' ≠ .omega →
    (t.at (p ++ p')).bind hdAr = l'.hdAr

mutual

/-- Label every function symbol with its number of arguments: a term over the ranked alphabet
`N × ℕ` with arity `Prod.snd`. -/
def rank : Pat N → Pat (N × ℕ)
  | .omega => .omega
  | .app f args => .app (f, args.length) (rankArgs args)

/-- `rank` on an argument list. -/
def rankArgs : List (Pat N) → List (Pat (N × ℕ))
  | [] => []
  | t :: ts => rank t :: rankArgs ts

end

end Pat

/-- **Correctness with symbols compared by name and arity.** For a non-empty set of patterns other
than `ω` over names `N`, and an admissible state labelling of the automaton over the alphabet of
pairs `(name, arity)` with arity `Prod.snd`: for every closed term `t`, the matches announced along
the evaluation tree of `t.rank` are exactly the pairs `ℓ.rank@p` with `ℓ ∈ Ls` and `p ∈ D(t)` such
that `ℓ` matches `t` at `p` in names and numbers of arguments. -/
def RankedCorrect {N : Type} [DecidableEq N] (Ls : Finset (Pat N))
    (L : State (N × ℕ) → Position) : Prop :=
  Admissible Prod.snd (Ls.image Pat.rank) L → Ls.Nonempty → (∀ l ∈ Ls, l ≠ .omega) →
    ∀ t : Pat N, t.Closed →
      output Prod.snd (Ls.image Pat.rank) L t.rank =
        {a | ∃ l ∈ Ls, a.pat = l.rank ∧ a.pos ∈ t.dom ∧ l.MatchesArity t a.pos}

/-- **Correctness with symbols compared by name and arity, with merc's partition.** As
`RankedCorrect`, for the automaton that partitions derivatives with `MercDepends`. -/
def RankedCorrectMerc {N : Type} [DecidableEq N] (Ls : Finset (Pat N))
    (L : State (N × ℕ) → Position) : Prop :=
  AdmissibleBy (MercDepends Prod.snd (Ls.image Pat.rank)) Prod.snd (Ls.image Pat.rank) L → Ls.Nonempty → (∀ l ∈ Ls, l ≠ .omega) →
    ∀ t : Pat N, t.Closed →
      outputBy (MercDepends Prod.snd (Ls.image Pat.rank)) Prod.snd (Ls.image Pat.rank) L t.rank =
        {a | ∃ l ∈ Ls, a.pat = l.rank ∧ a.pos ∈ t.dom ∧ l.MatchesArity t a.pos}

/-! ## Open subject terms -/

namespace Pat

mutual

/-- Replace every variable `ω` of a term by the constant `v`. -/
def fill (v : F) : Pat F → Pat F
  | .omega => .app v []
  | .app f args => .app f (fillArgs v args)

/-- `fill` on an argument list. -/
def fillArgs (v : F) : List (Pat F) → List (Pat F)
  | [] => []
  | t :: ts => fill v t :: fillArgs v ts

end

end Pat

/-- **Correctness for open subject terms.** For patterns other than `ω` that respect the arities,
a non-empty pattern set and an admissible state labelling: for every constant `v` that occurs in no
pattern and every term `t` that respects the arities, possibly containing the variable `ω`, the
matches announced along the evaluation tree of `t` with every `ω` replaced by `v` are exactly the
pairs `ℓ@p` with `ℓ ∈ Ls` and `p ∈ D(t)` such that `ℓ` matches `t` at `p`. -/
def OpenCorrect (ar : F → ℕ) (Ls : Finset (Pat F)) (L : State F → Position) : Prop :=
  Admissible ar Ls L → Ls.Nonempty → (∀ l ∈ Ls, l ≠ .omega ∧ l.WF ar) →
    ∀ v, NotInPatterns Ls v → ar v = 0 →
    ∀ t : Pat F, t.WF ar →
      output ar Ls L (t.fill v) = {a | a.pat ∈ Ls ∧ a.pos ∈ t.dom ∧ a.pat.Matches t a.pos}

/-- **Correctness for open subject terms, with merc's partition.** As `OpenCorrect`, for the
automaton that partitions derivatives with `MercDepends`. -/
def OpenCorrectMerc (ar : F → ℕ) (Ls : Finset (Pat F)) (L : State F → Position) : Prop :=
  AdmissibleBy (MercDepends ar Ls) ar Ls L → Ls.Nonempty → (∀ l ∈ Ls, l ≠ .omega ∧ l.WF ar) →
    ∀ v, NotInPatterns Ls v → ar v = 0 →
    ∀ t : Pat F, t.WF ar →
      outputBy (MercDepends ar Ls) ar Ls L (t.fill v) =
        {a | a.pat ∈ Ls ∧ a.pos ∈ t.dom ∧ a.pat.Matches t a.pos}

end MercLib.SetAutomaton
