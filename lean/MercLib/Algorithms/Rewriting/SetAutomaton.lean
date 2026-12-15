module

public import MercLib.Theory.Rewriting.SetAutomaton
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.BooleanAlgebra

@[expose] public section

/-!
# The set automaton: construction and matching

The two algorithms on top of `MercLib.Theory.Rewriting.SetAutomaton`, after [Erkens2021]:
`construct` builds the tables of the automaton from the reachable states, and `findMatches` runs the
automaton on a term, with an explicit work set of configurations.

The configurations of `findMatches` are independent, so they may be processed in any order or in
parallel. The parameter `pick` takes that choice: it selects the non-empty batch of configurations
to process next, and the claim holds for every such choice. `construct` proceeds in rounds, since
the order cannot influence its result.

## Main definitions

- `Transition`, `Output`, `Automaton`: the entries of the tables `δ` and `η`, and the tables.
- `construct`: a worklist over the states.
- `findMatches`: the matches announced and the positions inspected, as a multiset.

## Main claims

- `ConstructCorrect`: `construct` terminates with exactly the reachable part of the automaton.
- `FindMatchesCorrect`: `findMatches` terminates with exactly the matches of the patterns, and
  inspects every position of the term exactly once.
-/

namespace MercLib.SetAutomaton

variable {F : Type} [DecidableEq F]

/-- An entry of the table `δ`: `⟨s, f, s', p'⟩` stands for `(s', p') ∈ δ(s, f)`. -/
structure Transition (F : Type) where
  /-- The state `s` the transition leaves. -/
  source : State F
  /-- The symbol `f` observed at the label of `s`. -/
  symbol : F
  /-- The state `s'` the transition leads to. -/
  target : State F
  /-- The position `p'` of `s'`, relative to that of `s`. -/
  pos : Position
deriving DecidableEq

/-- An entry of the table `η`: `⟨s, f, a⟩` stands for `a ∈ η(s, f)`. -/
structure Output (F : Type) where
  /-- The state `s`. -/
  state : State F
  /-- The symbol `f` observed at the label of `s`. -/
  symbol : F
  /-- The match `a` announced, at a position relative to that of `s`. -/
  announcement : At F
deriving DecidableEq

/-- The tables of a set automaton: `⟨s, f, s', p'⟩ ∈ delta` and `⟨s, f, a⟩ ∈ eta` stand for
`(s', p') ∈ δ(s, f)` and `a ∈ η(s, f)`. -/
structure Automaton (F : Type) where
  init : State F
  states : Finset (State F)
  delta : Finset (Transition F)
  eta : Finset (Output F)

/-- A configuration `(s, p)`: state `s` is to be evaluated at position `p` of the term. -/
abbrev Config (F : Type) := State F × Position

section Construct

variable [Fintype F] (ar : F → ℕ) (Ls : Finset (Pat F)) (L : State F → Position)

/-- The entries of the table `δ` for the state `s`. -/
def edges (s : State F) : Finset (Transition F) :=
  Finset.univ.biUnion fun f => (delta ar Ls s (L s) f).image fun n => ⟨s, f, n.1, n.2⟩

/-- The entries of the table `η` for the state `s`. -/
def outputs (s : State F) : Finset (Output F) :=
  Finset.univ.biUnion fun f => (eta ar s (L s) f).image fun a => ⟨s, f, a⟩

/-- Construct the automaton: `Q` holds the states whose table entries are not computed yet. -/
def construct : Automaton F := Id.run do
  let mut S : Finset (State F) := {initial Ls}
  let mut Q : Finset (State F) := {initial Ls}
  let mut δ : Finset (Transition F) := ∅
  let mut η : Finset (Output F) := ∅
  while Q ≠ ∅ do
    let E := Q.biUnion (edges ar Ls L)
    δ := δ ∪ E
    η := η ∪ Q.biUnion (outputs ar L)
    let T := E.image Transition.target
    Q := T \ S
    S := S ∪ T
  return ⟨initial Ls, S, δ, η⟩

end Construct

section FindMatches

variable (M : Automaton F) (L : State F → Position)

/-- The matches announced in configuration `c` of the evaluation of `t`. -/
def Automaton.announced (t : Pat F) (c : Config F) : Finset (At F) :=
  match headAt t (c.2 ++ L c.1) with
  | some f => (M.eta.filter fun o => o.state = c.1 ∧ o.symbol = f).image fun o =>
      ⟨o.announcement.pat, c.2 ++ o.announcement.pos⟩
  | none => ∅

/-- The configurations that configuration `c` of the evaluation of `t` leads to. -/
def Automaton.successors (t : Pat F) (c : Config F) : Finset (Config F) :=
  match headAt t (c.2 ++ L c.1) with
  | some f => (M.delta.filter fun e => e.source = c.1 ∧ e.symbol = f).image fun e =>
      (e.target, c.2 ++ e.pos)
  | none => ∅

/-- Evaluate the automaton `M` on `t`: the matches, and the positions inspected with multiplicity.
`pick` chooses the configurations to process next. -/
def findMatches (pick : Finset (Config F) → Finset (Config F)) (t : Pat F) :
    Finset (At F) × Multiset Position := Id.run do
  let mut W : Finset (Config F) := {(M.init, [])}
  let mut A : Finset (At F) := ∅
  let mut inspected : Multiset Position := 0
  while W ≠ ∅ do
    let B := pick W
    A := A ∪ B.biUnion (M.announced L t)
    inspected := inspected + B.val.map fun c => c.2 ++ L c.1
    W := (W \ B) ∪ B.biUnion (M.successors L t)
  return (A, inspected)

end FindMatches

variable [Fintype F] (ar : F → ℕ) (Ls : Finset (Pat F)) (L : State F → Position)

/-- **Correctness of the construction**: the tables of `construct` are exactly `δ` and `η` on the
reachable states. -/
def ConstructCorrect : Prop :=
  Admissible ar Ls L → (∀ l ∈ Ls, l ≠ .omega ∧ l.WF ar) →
    let M := construct ar Ls L
    M.init = initial Ls ∧ (∀ s, s ∈ M.states ↔ Reachable ar Ls L s) ∧
      (∀ s f s' p', ⟨s, f, s', p'⟩ ∈ M.delta ↔
        Reachable ar Ls L s ∧ (s', p') ∈ delta ar Ls s (L s) f) ∧
      (∀ s f a, ⟨s, f, a⟩ ∈ M.eta ↔ Reachable ar Ls L s ∧ a ∈ eta ar s (L s) f)

/-- **Correctness of matching**: for every way of choosing the batches, `findMatches` on the
constructed automaton returns exactly the matches of the patterns in `t` and inspects every position
of `t` exactly once. -/
def FindMatchesCorrect (pick : Finset (Config F) → Finset (Config F)) : Prop :=
  Admissible ar Ls L → Ls.Nonempty → (∀ l ∈ Ls, l ≠ .omega ∧ l.WF ar) →
    (∀ W, W.Nonempty → (pick W).Nonempty ∧ pick W ⊆ W) →
    ∀ t : Pat F, t.Closed → t.WF ar →
      let r := findMatches (construct ar Ls L) L pick t
      (r.1 : Set (At F)) = {a | a.pat ∈ Ls ∧ a.pos ∈ t.dom ∧ a.pat.Matches t a.pos} ∧ r.2 = t.dom.val

end MercLib.SetAutomaton
