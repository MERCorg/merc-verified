# Audit: `merc_sabre` `#[cfg(feature = "lean")]` variants & Sabre spec-review items (Q2, Q3, Q6)

Date: 2026-12-14
Repository: `merc-verified` (HEAD `3152858`), `3rd-party/merc` checked out at `81e23cf7` (`origin/feature/lean`).

## 0. Submodule finding (Step 1)

- Commit `3152858` ("Replaced axioms by models") inadvertently updated the `3rd-party/merc`
  submodule pointer from `81e23cf7` back to `11f73940` (an older rebase of `feature/lean` that
  does not even define the `lean` feature in `merc_sabre`).
- Checked out `81e23cf7` in `3rd-party/merc`.
- Verified `cargo build -p merc_sabre` and `cargo test --features lean -p merc_sabre` both pass
  (75 unit/integration tests + 1 doctest, 0 failures).

## 1. Line-by-line audit of all 8 `#[cfg(feature = "lean")]` variants in `merc_sabre`

Checked all files under `3rd-party/merc/crates/rewriter/sabre/` (including `utilities/position.rs`
and `utilities/data_position.rs`, which have no `#[cfg(feature = "lean")]` forks) and
`3rd-party/merc/crates/rewriter/data/src/` (no `#[cfg(feature = "lean")]` forks).

| # | File | Function | `not(lean)` | `lean` | Result | Differences found |
|---|---|---|---|---|---|---|
| 1 | `set_automaton/automaton.rs` | `State::derive_transition` | 436–474 | 477–518 | **Match** | Replaces `.into_iter().map(...).collect()` and `Vec::append` with index `while` loops + `.clone()`. Identical algorithm, `apma` branch, `build_set_automaton_destinations` call, and `sort_unstable_by`. |
| 2 | `set_automaton/automaton.rs` | `State::add_fresh_match_goals` | 564–630 | 633–690 | **Match** (minor note) | Replaces `.iter().enumerate().find(...).map(...)`, `for`, and `vec![..]` with index `while` loops and `Vec::new()` + `push`. Omits `debug_assert!(gcp_length <= pos.len())` (line 605), but the next line `&pos.indices()[gcp_length..]` panics on the exact same condition in both debug and release builds. Inner `j` loop does not short-circuit on match, but sets the same `Some(k)` with no side effects and stops the outer loop. |
| 3 | `set_automaton/automaton.rs` | `State::classify_match_goal` | 694–731 | 734–779 | **Minor divergence** | (a) Omits `debug_assert!(!mg.obligations.is_empty())` (line 700; release builds behave identically). (b) **Evaluation order difference:** in the `obligations.len() == 1` branch, `not(lean)` (lines 708–709) checks `mo.position == *label` *before* calling `mo.pattern.data_function_symbol()`, whereas `lean` (line 742 → `is_reduced` at line 957) calls `mo.pattern.data_function_symbol()` *before* checking `mo.position == *label`. Since `data_function_symbol()` panics on variables/binders (`data_expression.rs:104`), `lean` would panic earlier on malformed obligations with `position != *label`. Fixable by checking `mg.obligations[0].position == *label && Self::has_head(&mg.obligations[0], symbol)` in `classify_match_goal`. Discarded/Unchanged/Reducible loop matches `not(lean)` including checking `position == *label` before `has_head`. |
| 4 | `set_automaton/automaton.rs` | `State::compute_derivative` (+ `reduce_obligations`, `is_reduced`, `reduce_obligation`) | 789–887 | 891–981 | **Match** | Drops `trace!` logging; replaces `for`/`enumerate`/`.first().expect(...)` with index `while` loops and `data_arguments_vec`. `assert!(arguments.len() <= arity)` (line 965) fails on the exact same condition as `assert!(index < arity)` for all `index < arguments.len()` (line 826). Exact same `sort_unstable_by_key`, `symbols_seen` updates, and helper order. |
| 5 | `set_automaton/automaton.rs` | `State::new` | 984–1004 | 1007–1034 | **Match** | Replaces `.iter().filter().flat_map().map().min()` with nested index `while` loops. Tie-breaking matches `Iterator::min` (replaces accumulator only on `Ordering::Less`, keeping the first minimum). Identical `.expect(...)` panic message. |
| 6 | `set_automaton/match_goal.rs` | `MatchGoal::partition` | 84–108 | 111–133 | **Match** | Drops `trace!` logging; replaces `.iter().any(...)` with an index `while` loop and `vec![goals]` with `Vec::new()` + `push`. |
| 7 | `set_automaton/match_goal.rs` | `MatchGoal::common_prefix_length` | 136–141 | 144–151 | **Divergence on debug assert** | `not(lean)` asserts `debug_assert_eq!(pos1.len(), pos2.len())` before `.zip(...).take_while(...).count()`; `lean` omits the `debug_assert_eq!`. `common_prefix_length` is a private `fn` called only twice in `greatest_common_prefix` (lines 49, 58), both times on slices truncated to `compare_length = min(gcp_length, ...)` (always equal length). Adding `debug_assert_eq!` to `lean` makes Charon (debug build) emit a panic branch, requiring `pos1.val.length = pos2.val.length` in `CommonPrefixLengthSpec`. |
| 8 | `set_automaton/match_goal.rs` | `partition_by_position` | 206–249 | 177–202 | **ALGORITHM VIOLATION (D2)** | `not(lean)` groups indices in `ahash::HashMap<&DataPosition, Vec<usize>>`, collects into `Vec<(&DataPosition, Vec<usize>)>`, and calls `sort_unstable()`. `lean` constructs `Vec<(DataPosition, usize)>` and calls `sort_unstable()` directly without a `HashMap`. Outputs are bit-for-bit identical (same partition order and goal order within each partition), but data structure and algorithm differ — violating `rust-conventions`. **Requires decision: Option A (rewrite `lean` with `HashMap`) vs Option B (adopt sort-based algorithm in `merc` main and delete the `lean` fork).** |

## 2. Spec-review items Q2, Q3, Q6 analysis (Step 3)

### Q2 — Distinct destination positions `(destinations.val.map (toPos ·.1)).Nodup`

- **Status:** True and provable under the existing hypotheses (`StepInv`).
- **Proof sketch:**
  1. Every non-empty `AnnCmp` equivalence class `K` has a unique shortest (prefix-minimum)
     announcement position `p_min ∈ posMA K`, which is a prefix of every announcement (and by
     `StepInv.below`, every obligation) in `K`. Hence `gcpOf K = p_min ∈ posMA K`.
  2. Distinct `AnnCmp` classes `K₁ ≠ K₂` have incomparable `p_min(K₁)` and `p_min(K₂)`, hence
     `gcpOf K₁ ≠ gcpOf K₂`.
  3. `InitialState` destinations sit at distinct `l ++ [j]` (`1 ≤ j ≤ arity`) where `l ++ [j]` is
     incomparable to every obligation in every partition `K`, so `l ++ [j] ≠ gcpOf K` (since any
     obligation in `K` has `gcpOf K` as a prefix).
- **Recommendation:** Add `(destinations.val.map (toPos ·.1)).Nodup` to `DeriveTransitionSpec`
  (and prove it in `Transition_Proofs.lean`).

### Q3 — Preserving `StepInv` across transitions (`DeriveTransitionPreservesInvSpec`)

- **Finding:** `StepInv` as currently written is **not** inductively preserved by
  `derive_transition` + `State::new`:
  - **Counterexample for `StepInv.comparable_label`:**
    Take `s.label = [1]` with two root goals: `g₁` having obligations `{a@[1], b@[2]}` and `g₂`
    having obligations `{b@[2], c@[2, 1]}` (constants `a, b, c` of arity 0).
    All 6 fields of `StepInv` hold on `s` (`[2]` and `[2, 1]` are incomparable to `[1]`).
    On symbol `a`, `g₁` reduces to `{b@[2]}` and `g₂` is unchanged (`{b@[2], c@[2, 1]}`); both stay
    in one partition with `gcp = []`, and `State::new` selects `s'.label = [2]`.
    Then `g₂` has obligation `[2, 1]`, which is comparable to `s'.label = [2]` with `[2, 1] ≠ [2]`.
- **What IS inductively preserved:**
  - Strengthening `comparable_label` to the full Proposition 2 **antichain** property:
    `∀ g₁ ∈ s.match_goals.val, ∀ mo₁ ∈ g₁.obligations.val, ∀ g₂ ∈ s.match_goals.val, ∀ mo₂ ∈ g₂.obligations.val, Position.Comparable (toPos mo₁.position) (toPos mo₂.position) → toPos mo₁.position = toPos mo₂.position`.
  - Together with `StepInv.label`, `antichain` implies `comparable_label` and is preserved by
    `derive_transition` + `State::new` (every old obligation `q ≠ l` is incomparable to `l`, hence
    incomparable to every new obligation `l ++ [i]`; two new obligations `l ++ [i]` and `l ++ [j]`
    have equal length; shortening by `gcp` preserves comparability/equality).
  - Moreover, Q2's lemma (`gcpOf K ∈ posMA K`) guarantees every `Goals gs` destination has a root
    goal, so `State::new gs` always returns `ok s'` satisfying `StepInv.label`.
- **Decision needed:** Replace `comparable_label` with `antichain` in `StepInv` (or keep
  `comparable_label` in `StepInv` and define a stronger `ReachableInv` for
  `DeriveTransitionPreservesInvSpec`)? And should `DeriveTransitionPreservesInvSpec` be added as an
  8th headline in this pass or deferred to the `SetAutomaton::build` phase?

### Q6 — Unused hypotheses audit

| Hypothesis / Field | `compute_derivative_spec` | `derive_transition_spec` | `derive_transition_rules_spec` | `DeriveTransitionPreservesInvSpec` (Q3) |
|---|---|---|---|---|
| `StepInv.below` | unused | used | used | used |
| `StepInv.distinct` | used | used | used | used |
| `StepInv.wf.1` (`rule.lhs`) | unused | unused | unused | **used** |
| `StepInv.wf.2` (`mo.pattern`) | used | used | used | used |
| `StepInv.label` | unused | unused | unused | **used** (links `antichain` to `l`) |
| `StepInv.comparable_label` | unused | used | used | **used** (needs `antichain`) |
| `StepInv.bounded.1` (`s.label`) | unused (implied by `Small.1`) | unused (implied by `Small.1`) | unused (implied by `Small.1`) | used |
| `StepInv.bounded.2` (`GoalBounded`) | used | used | used | used |
| `rules.val ≠ []` | N/A | **used** | unused (dead `hLs` at `Transition_Proofs.lean:1260`) | unused |
| `hwfr` (`r ∈ rules.val` `Dom`/`≠ ω`/`WF`) | N/A | unused | unused | **used** |

- **Decision needed:** Keep the uniform `StepInv` + `hwfr` hypotheses on the one-step specs (and
  document in `SetAutomatonStep.lean` that `StepInv.label`, `StepInv.wf.1`, and `hwfr` are state
  invariants required for multi-step preservation / `MercLib`), OR strip unused hypotheses from the
  one-step specs and keep them only on `DeriveTransitionPreservesInvSpec`?
