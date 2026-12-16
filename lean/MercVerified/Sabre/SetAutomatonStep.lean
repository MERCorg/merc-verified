module

public import MercVerified.Basic
public import MercLib.Theory.Rewriting.SetAutomatonPartition

@[expose] public section

noncomputable section

/-!
# One step of merc's set automaton construction

The statements relate `State::derive_transition` of `merc_sabre`
(`crates/rewriter/sabre/src/set_automaton/automaton.rs`, the `lean` variants) to one transition
`deltaBy (MercDepends ar Ls)` and the output `eta` of the set automaton of [Erkens2021], as
formalised in `MercLib.Theory.Rewriting.SetAutomaton` and `SetAutomatonPartition`.

The statements are about the code Aeneas translates: the `#[cfg(feature = "lean")]` variants of
`derive_transition`, `compute_derivative`, `classify_match_goal`, `add_fresh_match_goals`,
`MatchGoal::partition`, `State::new` and `common_prefix_length` (while `partition_by_position` is
shared with merc's default build). That the `lean` variants compute what merc's default build runs
is not proved; the `rust-conventions` skill requires them to be the same algorithm.

## Differences from [Erkens2021]

Kept up to date with every statement change. Each item says where the statement departs from the
paper's automaton (Sections 4.2-4.7) and why.

1. **merc's partition.** The destinations are `deltaBy (MercDepends ar Ls)`, not the paper's
   `delta` (classes of `Depends`, Section 4.3): merc also groups goals announced at comparable
   positions. `MercLib.Theory.Rewriting.SetAutomatonPartition` proves the paper's theorems for this
   partition (`MercPartitionAdmissible`).
2. **Rules, not patterns.** The paper has a set of patterns; merc announces rules. Several rules
   can share a left-hand side (with different conditions or right-hand sides), and the rewriter
   tries every announced rule (`sabre_rewriter.rs`), so the automaton must announce each of them.
   The theory reads only `toPat lhs`, so `ComputeDerivativeSpec` and `DeriveTransitionSpec` cannot
   tell such rules apart; `DeriveTransitionRulesSpec` states, at merc's level, that the announced
   rules are exactly the rules of the completed goals, that every goal in a destination is either a
   fresh goal of one of `rules` or the survival (unchanged or reduced) of a goal of `s`, that every
   unchanged or reducible goal of `s` survives into some destination with its rule and obligations,
   and that the fresh goals carry every rule with its exact `lhs`.
3. **Variables are `ω`.** merc's left-hand sides may be non-linear; the automaton sees their linear
   skeleton (`toPat`).
4. **First-order terms only.** merc's data expressions also have machine numbers, binders, where
   clauses and higher-order applications; the paper's terms do not. merc's construction panics on
   them (`data_function_symbol`), and its rewriter does not build automata for rules with them in
   the left-hand side. The statements assume `Dom` of every left-hand side and obligation.
5. **Proposition 2 is a hypothesis.** The paper proves that the obligation positions of a reachable
   state form an antichain (pairwise incomparable or equal). Here `StepInv.comparable_label`
   assumes the one-step slice needed by `DeriveTransitionSpec` (merc puts the fresh goals at `l.i`
   into the partition with an obligation *comparable* to `l.i`, where `MercDepends` needs a
   *shared* position, so without it merc and the theory differ), while `ReachableInv` carries the
   full antichain and `DeriveTransitionPreservesInvSpec` proves that `derive_transition` followed
   by `State::new` preserves `ReachableInv`.
6. **The initial state as a destination.** merc returns `InitialState` instead of the goals
   `ℓ@l.i → ℓ@l.i`; `absDest` reads it as `initial Ls`, which is `lift` of those goals.
7. **At least one rule.** With no rules merc returns `InitialState` destinations where the theory
   has none; the paper also assumes a non-empty pattern set.
8. **Not specified:** the counter `symbols_seen` (below), the order of destinations, the order and
   multiplicity of goals and obligations, the right-hand sides and conditions of rules in the
   theory-level specs (`ComputeDerivativeSpec`, `DeriveTransitionSpec`; `DeriveTransitionRulesSpec`
   preserves full `Rule` identity), and the APMA variant (`apma = true`). Destinations have distinct
   positions (`Nodup` in `DeriveTransitionSpec`).
9. **Machine integers.** `Bounded`, `Small` and `TransitionSmall` exclude overflow of `usize`; the
   paper has unbounded naturals.

`MatchAnnouncement::symbols_seen` is not specified: it is part of merc's algorithm (Sabre uses it to
find the configuration at which a matched pattern begins), not of the set automaton of the theory.

## Terms

merc's terms (`merc_aterm`, `merc_data`) are not translated by Aeneas. `MercVerified/Code/` models
them (`TypesExternal.lean`, `FunsExternal.lean`): a `DataExpression` is an inductive type with the
kinds of merc's `DataExpressionKind`, a `DataFunctionSymbol` its name and sort, and the functions on
them follow the Rust code they cite. The function symbols of the theory are merc's
`DataFunctionSymbol`s, and `toPat` reads a data expression as a pattern.

## Positions

`DataPosition` stores its indices in a `SmallVec`, which `MercVerified/Code/TypesExternal.lean` and
`FunsExternal.lean` model as the list of its elements (`smallvec.SmallVec.toList`); `toPos` reads
it as a `Position` of the theory.
-/

open Aeneas Aeneas.Std Result
open MercLib.SetAutomaton

namespace MercVerified.Sabre

open verified

abbrev DataExpression := merc_data.data_expression.inner.DataExpression
abbrev DataFunctionSymbol := merc_data.data_expression.inner.DataFunctionSymbol
abbrev DataFunctionSymbolRef := merc_data.data_expression.inner.DataFunctionSymbolRef
abbrev Rule := merc_sabre.rewrite_specification.Rule
abbrev DataPosition := merc_sabre.utilities.data_position.DataPosition
abbrev MatchObligation := merc_sabre.set_automaton.automaton.MatchObligation
abbrev MatchAnnouncement := merc_sabre.set_automaton.automaton.MatchAnnouncement
abbrev MatchGoal := merc_sabre.set_automaton.match_goal.MatchGoal
abbrev SAState := merc_sabre.set_automaton.automaton.State
abbrev GoalsOrInitial := merc_sabre.set_automaton.automaton.GoalsOrInitial

/-! ### Positions -/

/-- The position a `DataPosition` denotes: its indices (counted from 1, as in the theory). -/
def toPos (p : DataPosition) : Position :=
  (smallvec.SmallVec.toList (merc_sabre.utilities.position.ExplicitPosition.indices p)).map (·.val)

/-- A position whose `SmallVec` fits in memory, as every position merc builds does: the uniform
length bound used by the `SmallVec` model theorems (`MercVerified/Code/FunsExternal.lean`). -/
def Bounded (p : DataPosition) : Prop :=
  (smallvec.SmallVec.toList (merc_sabre.utilities.position.ExplicitPosition.indices p)).length < Std.Usize.max

/-- `MatchGoal::pos_comparable` decides whether one position is a prefix of the other. -/
def PosComparableSpec : Prop :=
  ∀ p1 p2 : DataPosition, Bounded p1 → Bounded p2 →
    ∃ b, merc_sabre.set_automaton.match_goal.MatchGoal.pos_comparable p1 p2 = ok b ∧
      (b = true ↔ Position.Comparable (toPos p1) (toPos p2))

/-- `MatchGoal::common_prefix_length` is the length of the longest common prefix. -/
def CommonPrefixLengthSpec : Prop :=
  ∀ pos1 pos2 : Slice Std.Usize,
    ∃ n, merc_sabre.set_automaton.match_goal.MatchGoal.common_prefix_length pos1 pos2 = ok n ∧
      n.val = (Position.lcp (pos1.val.map (·.val)) (pos2.val.map (·.val))).length

/-- The announcement and obligation positions of a list of goals. -/
def goalPositions (gs : List MatchGoal) : Finset Position :=
  (gs.flatMap fun g =>
    toPos g.announcement.position :: g.obligations.val.map (toPos ·.position)).toFinset

/-- Every position of a goal is `Bounded`. -/
def GoalBounded (g : MatchGoal) : Prop :=
  Bounded g.announcement.position ∧ ∀ mo ∈ g.obligations.val, Bounded mo.position

/-- `MatchGoal::greatest_common_prefix` of a non-empty list of goals is the greatest common prefix
of all their announcement and obligation positions. -/
def GreatestCommonPrefixSpec : Prop :=
  ∀ goals : Slice MatchGoal, goals.val ≠ [] → (∀ g ∈ goals.val, GoalBounded g) →
    ∃ p, merc_sabre.set_automaton.match_goal.MatchGoal.greatest_common_prefix goals = ok p ∧
      toPos p = Position.gcp (goalPositions goals.val)

/-- `MatchGoal::remove_prefix goals n` removes the first `n` indices of every announcement and
obligation position, and changes nothing else (`shorten` of the theory, given that every
position has at least `n` indices). -/
def RemovePrefixSpec : Prop :=
  ∀ (goals : alloc.vec.Vec MatchGoal) (n : Std.Usize), (∀ g ∈ goals.val, GoalBounded g) →
    (∀ p ∈ goalPositions goals.val, n.val ≤ p.length) →
    ∃ goals', merc_sabre.set_automaton.match_goal.MatchGoal.remove_prefix goals n = ok goals' ∧
      goals'.val.map (fun g => (g.announcement.rule, g.announcement.symbols_seen,
          toPos g.announcement.position, g.obligations.val.map fun mo => (mo.pattern, toPos mo.position))) =
        goals.val.map (fun g => (g.announcement.rule, g.announcement.symbols_seen,
          (toPos g.announcement.position).drop n.val,
          g.obligations.val.map fun mo => (mo.pattern, (toPos mo.position).drop n.val)))

/-! ### Terms as patterns -/

mutual

/-- A data expression read as a pattern of the theory, over merc's function symbols: a variable is
`ω` (merc's left-hand sides may be non-linear; the automaton only sees their linear skeleton), a
function symbol is a constant, and an application of a function symbol is that symbol applied to
the arguments. The other kinds are outside `Dom`; they are read as `ω`, and no statement asks
about them. -/
def toPat : DataExpression → Pat DataFunctionSymbol
  | .var _ _ => .omega
  | .sym f => .app f []
  | .app (.sym f) args => .app f (toPatArgs args)
  | _ => .omega

/-- `toPat` of every argument. -/
def toPatArgs : List DataExpression → List (Pat DataFunctionSymbol)
  | [] => []
  | a :: args => toPat a :: toPatArgs args

end

mutual

/-- The data expressions the set automaton is built for: variables, function symbols, and
applications of a function symbol to such expressions, with at most `usize::MAX` arguments (as
every term in memory). merc's construction panics on the other kinds (machine numbers, binders,
where clauses and applications whose head is not a function symbol). -/
def Dom : DataExpression → Prop
  | .var _ _ => True
  | .sym _ => True
  | .app (.sym _) args => args.length ≤ Std.Usize.max ∧ DomArgs args
  | _ => False

/-- `Dom` of every argument. -/
def DomArgs : List DataExpression → Prop
  | [] => True
  | a :: args => Dom a ∧ DomArgs args

end

/-! ### Abstraction of merc's states -/

/-- A match obligation as a pattern at a position. -/
def absObl (mo : MatchObligation) : At DataFunctionSymbol :=
  ⟨toPat mo.pattern, toPos mo.position⟩

/-- A match announcement as the left-hand side of its rule at a position. -/
def absAnn (a : MatchAnnouncement) : At DataFunctionSymbol :=
  ⟨toPat a.rule.lhs, toPos a.position⟩

/-- A match goal of merc as a goal of the theory. It forgets `symbols_seen`, the right-hand side
and the conditions of the rule, and the order and multiplicity of the obligations. -/
def absGoal (g : MatchGoal) : Goal DataFunctionSymbol :=
  ⟨(g.obligations.val.map (absObl)).toFinset, absAnn g.announcement⟩

/-- A list of match goals as a state of the theory. -/
def absGoals (gs : List MatchGoal) : MercLib.SetAutomaton.State DataFunctionSymbol :=
  (gs.map (absGoal)).toFinset

/-- The patterns `Ls` of the theory: the left-hand sides of the rules. -/
def patterns (rules : List Rule) : Finset (Pat DataFunctionSymbol) :=
  (rules.map fun r => toPat r.lhs).toFinset

/-- A destination of `derive_transition` as a destination of the theory: `InitialState` is the
initial state `initial Ls`. -/
def absDest (Ls : Finset (Pat DataFunctionSymbol)) :
    DataPosition × GoalsOrInitial → Config DataFunctionSymbol
  | (p, .InitialState) => ⟨initial Ls, toPos p⟩
  | (p, .Goals gs) => ⟨absGoals gs.val, toPos p⟩

/-- The hypotheses under which merc's state `s` represents a state of the theory, for the arity
function `ar`:
1. every obligation lies at or below its goal's announcement;
2. the obligations of a goal are at distinct positions, and there is at least one;
3. every pattern (obligation and left-hand side) is in `Dom`, respects the arities and is not
   `ω`;
4. the label is an obligation position of a root goal (`LocallyAdmissible`);
5. an obligation comparable to the label is at the label (the obligation positions of a
   reachable state form an antichain, and the label is one of them). merc puts the fresh goals at
   `l.i` into the first partition with an obligation position *comparable* to `l.i`, while
   `MercDepends` needs a *shared* position; this hypothesis makes the two agree. Without it the
   transition can differ from the theory (a goal with an obligation strictly above the label
   takes in the fresh goals below the label);
and every position is `Bounded`.

Note that `StepInv` is a uniform state invariant shared by the one-step specifications: `label`,
the `rule.lhs` conjunct of `wf`, and the rule well-formedness hypothesis of `DeriveTransitionSpec`
are not inspected by `DeriveTransitionSpec` (and `ComputeDerivativeSpec` additionally does not
inspect `below`, `comparable_label`, `Bounded s.label`, or `Bounded g.announcement.position`), but
are required for multi-step invariant preservation (`DeriveTransitionPreservesInvSpec`) and for
connecting to `MercLib`'s admissible-labelling theorems. -/
structure StepInv (ar : DataFunctionSymbol → ℕ) (s : SAState) : Prop where
  below : ∀ g ∈ s.match_goals.val, ∀ mo ∈ g.obligations.val,
    Position.Below (toPos mo.position) (toPos g.announcement.position)
  distinct : ∀ g ∈ s.match_goals.val,
    (g.obligations.val.map (toPos ·.position)).Nodup ∧ g.obligations.val ≠ []
  wf : ∀ g ∈ s.match_goals.val, (Dom g.announcement.rule.lhs ∧ toPat g.announcement.rule.lhs ≠ .omega ∧
      (toPat g.announcement.rule.lhs).WF ar) ∧
    ∀ mo ∈ g.obligations.val, Dom mo.pattern ∧ toPat mo.pattern ≠ .omega ∧ (toPat mo.pattern).WF ar
  label : ∃ g ∈ s.match_goals.val, toPos g.announcement.position = [] ∧
    ∃ mo ∈ g.obligations.val, toPos mo.position = toPos s.label
  comparable_label : ∀ g ∈ s.match_goals.val, ∀ mo ∈ g.obligations.val,
    Position.Comparable (toPos mo.position) (toPos s.label) → toPos mo.position = toPos s.label
  bounded : Bounded s.label ∧ ∀ g ∈ s.match_goals.val, GoalBounded g

/-- The inductive invariant of reachable set-automaton states: `StepInv` strengthened with the full
Proposition 2 antichain property (any two comparable obligation positions across the whole state
are equal). `StepInv.comparable_label` alone is not inductive because `State::new` selects a new
label for the next state; `antichain` together with `StepInv.label` implies `comparable_label` and
is preserved by `derive_transition` followed by `State::new`. -/
structure ReachableInv (ar : DataFunctionSymbol → ℕ) (s : SAState) : Prop extends StepInv ar s where
  antichain : ∀ g₁ ∈ s.match_goals.val, ∀ mo₁ ∈ g₁.obligations.val,
    ∀ g₂ ∈ s.match_goals.val, ∀ mo₂ ∈ g₂.obligations.val,
    Position.Comparable (toPos mo₁.position) (toPos mo₂.position) →
      toPos mo₁.position = toPos mo₂.position

/-- The machine-integer bounds that one step needs, for a symbol of arity `arity`: the counter
`symbols_seen` of every goal can be incremented, the obligations of a goal after reducing one of
them still fit in a `Vec`, and the label can be extended by one index. Reaching them would take
more memory than a machine has. -/
def Small (s : SAState) (arity : Std.Usize) : Prop :=
  (toPos s.label).length + 1 < Std.Usize.max ∧
  ∀ g ∈ s.match_goals.val, g.announcement.symbols_seen.val < Std.Usize.max ∧
    g.obligations.val.length + arity.val < Std.Usize.max

/-- The machine-integer bounds of `derive_transition` beyond `Small`: the vectors it builds (the
new goals and their obligation positions, the goals of a destination with the fresh goals added,
the destinations) and the loop counter up to `arity + 1` fit in a `Usize`. -/
def TransitionSmall (s : SAState) (arity : Std.Usize) (rules : Slice Rule) : Prop :=
  (s.match_goals.val.map fun g => g.obligations.val.length + arity.val + 1).sum +
    arity.val * (rules.val.length + 1) + 1 < Std.Usize.max

/-! ### Headlines -/

/-- **The derivative.** `compute_derivative` classifies the goals of `s` into completed goals
(whose announcements are the output `eta`), discarded goals (whose obligation at `s.label` has a
head other than `symbol`), and unchanged and reduced goals (which are the goals of the derivative
`deriv` other than the fresh ones; `deriv` with no patterns adds no fresh goals, as merc adds them
later in `add_fresh_match_goals`). merc's completed goals are the goals whose obligations all reduce
away, which `deriv` drops. -/
def ComputeDerivativeSpec (ar : DataFunctionSymbol → ℕ) : Prop :=
  ∀ (s : SAState) (symbol : DataFunctionSymbol) (arity : Std.Usize),
    StepInv ar s → Small s arity → arity.val = ar (symbol) →
    ∃ d, merc_sabre.set_automaton.automaton.State.compute_derivative s symbol arity = ok d ∧
      absGoals (d.unchanged.val ++ d.reduced.val) =
        deriv ar ∅ (absGoals s.match_goals.val) (toPos s.label) (symbol) ∧
      (absGoals d.completed.val).image Goal.announcement =
        eta ar (absGoals s.match_goals.val) (toPos s.label) (symbol)

/-- **One transition.** For the set automaton (`apma = false`), `derive_transition` returns the
output `eta` and the destinations `deltaBy (MercDepends ar Ls)` of the state `s` for `symbol`,
with distinct destination positions (`Nodup`), where `Ls` are the left-hand sides of the rules.
There must be at least one rule: with none, merc still returns the destination `InitialState` at
every argument position `l.i` that no partition covers, while `deltaBy` has no fresh goals and so
no destination there. -/
def DeriveTransitionSpec (ar : DataFunctionSymbol → ℕ) : Prop :=
  ∀ (s : SAState) (symbol : DataFunctionSymbol) (arity : Std.Usize) (rules : Slice Rule),
    StepInv ar s → Small s arity → TransitionSmall s arity rules →
    arity.val = ar (symbol) → rules.val ≠ [] →
    (∀ r ∈ rules.val, Dom r.lhs ∧ toPat r.lhs ≠ .omega ∧ (toPat r.lhs).WF ar) →
    ∃ outputs destinations,
      merc_sabre.set_automaton.automaton.State.derive_transition s symbol arity rules false =
        ok (outputs, destinations) ∧
      (outputs.val.map (absAnn)).toFinset =
        eta ar (absGoals s.match_goals.val) (toPos s.label) (symbol) ∧
      (destinations.val.map (absDest (patterns rules.val))).toFinset =
        deltaBy (MercDepends ar (patterns rules.val)) ar (patterns rules.val)
          (absGoals s.match_goals.val) (toPos s.label) (symbol) ∧
      (destinations.val.map (toPos ·.1)).Nodup

/-- A goal `g` at a destination with position `p` is the one-step survival (unchanged or reduced,
and shortened by `p`) of a goal `g0` of `s` when reading `symbol` at `toPos s.label`. -/
def GoalStep (ar : DataFunctionSymbol → ℕ) (s : SAState) (symbol : DataFunctionSymbol)
    (p : Position) (g0 g : MatchGoal) : Prop :=
  g.announcement.rule = g0.announcement.rule ∧
  p ++ toPos g.announcement.position = toPos g0.announcement.position ∧
  ((toPos s.label ∉ pos (absGoal g0).obligations ∧
      (absGoal g).obligations =
        (absGoal g0).obligations.image (fun a => ⟨a.pat, shorten p a.pos⟩)) ∨
    ((∃ a ∈ (absGoal g0).obligations, a.pos = toPos s.label ∧ a.pat.hd = some symbol) ∧
      reduce ar (absGoal g0).obligations symbol (toPos s.label) ≠ ∅ ∧
      (absGoal g).obligations =
        (reduce ar (absGoal g0).obligations symbol (toPos s.label)).image
          (fun a => ⟨a.pat, shorten p a.pos⟩)))

/-- **The announced rules.** `DeriveTransitionSpec` sees a rule only through `toPat` of its
left-hand side, so it cannot tell rules with the same left-hand side apart (difference 2). Under
the same hypotheses, `derive_transition`:
1. announces exactly the rules of the completed goals of `s` (the goals whose only obligation is
   `symbol(ω, …, ω)` at the label, whose announcements form `eta`), at their positions;
2. puts only valid goals in every `Goals` destination: each goal is either a fresh goal of one of
   `rules` announced at an argument position `l.i` with `rule.lhs` as its sole obligation, or the
   one-step survival (`GoalStep`) of an unchanged or reducible goal of `s`;
3. preserves every surviving goal of `s`: every unchanged or reducible goal of `s` appears in some
   `Goals` destination via `GoalStep`, keeping its exact rule and unchanged/reduced obligations; and
4. at every argument position `l.i` (`1 ≤ i ≤ arity`, `l` the label), either returns the initial
   state, or returns a destination that holds, for every rule, a fresh goal of that rule: announced
   at `l.i` (relative to the destination's position) with `r.lhs` at `l.i` as its sole obligation. -/
def DeriveTransitionRulesSpec (ar : DataFunctionSymbol → ℕ) : Prop :=
  ∀ (s : SAState) (symbol : DataFunctionSymbol) (arity : Std.Usize) (rules : Slice Rule),
    StepInv ar s → Small s arity → TransitionSmall s arity rules →
    arity.val = ar symbol → rules.val ≠ [] →
    (∀ r ∈ rules.val, Dom r.lhs ∧ toPat r.lhs ≠ .omega ∧ (toPat r.lhs).WF ar) →
    ∃ outputs destinations,
      merc_sabre.set_automaton.automaton.State.derive_transition s symbol arity rules false =
        ok (outputs, destinations) ∧
      (outputs.val.map fun a => (a.rule, toPos a.position)).toFinset =
        ((s.match_goals.val.filter fun g =>
            decide ((absGoal g).obligations = {⟨shallow ar symbol, toPos s.label⟩})).map
          fun g => (g.announcement.rule, toPos g.announcement.position)).toFinset ∧
      (∀ d ∈ destinations.val, ∀ gs, d.2 = .Goals gs → ∀ g ∈ gs.val,
        (g.announcement.rule ∈ rules.val ∧ ∃ i, 1 ≤ i ∧ i ≤ arity.val ∧
          toPos d.1 ++ toPos g.announcement.position = toPos s.label ++ [i] ∧
          g.obligations.val.map (fun mo => (mo.pattern, toPos mo.position)) =
            [(g.announcement.rule.lhs, toPos g.announcement.position)]) ∨
        ∃ g0 ∈ s.match_goals.val, GoalStep ar s symbol (toPos d.1) g0 g) ∧
      (∀ g0 ∈ s.match_goals.val,
        (toPos s.label ∉ pos (absGoal g0).obligations ∨
          ((∃ a ∈ (absGoal g0).obligations, a.pos = toPos s.label ∧ a.pat.hd = some symbol) ∧
            reduce ar (absGoal g0).obligations symbol (toPos s.label) ≠ ∅)) →
        ∃ d ∈ destinations.val, ∃ gs, d.2 = .Goals gs ∧
          ∃ g ∈ gs.val, GoalStep ar s symbol (toPos d.1) g0 g) ∧
      ∀ i, 1 ≤ i → i ≤ arity.val →
        (∃ d ∈ destinations.val,
          d.2 = .InitialState ∧ toPos d.1 = toPos s.label ++ [i]) ∨
        ∃ d ∈ destinations.val, ∃ gs, d.2 = .Goals gs ∧ ∀ r ∈ rules.val, ∃ g ∈ gs.val,
          g.announcement.rule = r ∧
          toPos d.1 ++ toPos g.announcement.position = toPos s.label ++ [i] ∧
          g.obligations.val.map (fun mo => (mo.pattern, toPos mo.position)) =
            [(r.lhs, toPos g.announcement.position)]

/-- **Invariant preservation.** Under `ReachableInv ar s`, every `Goals gs` destination returned
by `derive_transition` (when wrapped in `State::new gs`) succeeds, keeps `match_goals = gs`, and
again satisfies `ReachableInv ar`. (`Small` and `TransitionSmall` are per-step machine-integer
bounds and are not preserved inductively.) -/
def DeriveTransitionPreservesInvSpec (ar : DataFunctionSymbol → ℕ) : Prop :=
  ∀ (s : SAState) (symbol : DataFunctionSymbol) (arity : Std.Usize) (rules : Slice Rule),
    ReachableInv ar s → Small s arity → TransitionSmall s arity rules →
    arity.val = ar symbol → rules.val ≠ [] →
    (∀ r ∈ rules.val, Dom r.lhs ∧ toPat r.lhs ≠ .omega ∧ (toPat r.lhs).WF ar) →
    ∃ outputs destinations,
      merc_sabre.set_automaton.automaton.State.derive_transition s symbol arity rules false =
        ok (outputs, destinations) ∧
      ∀ d ∈ destinations.val, ∀ gs, d.2 = .Goals gs →
        ∃ s', merc_sabre.set_automaton.automaton.State.new gs = ok s' ∧
          s'.match_goals = gs ∧ ReachableInv ar s'

end MercVerified.Sabre

end
