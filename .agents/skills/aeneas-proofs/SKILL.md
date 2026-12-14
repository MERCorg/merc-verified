---
name: aeneas-proofs
description: Aeneas-specific Lean 4 proof idioms, tactic hierarchy, banned patterns, loop/fold templates, profiling, and External model rules for `MercVerified/`. Use whenever writing, fixing, or reviewing Lean code under `MercVerified/`.
---

# Aeneas Proof Best Practices (`MercVerified/`)

This skill distils Aeneas's upstream best practices (`3rd-party/aeneas/documentation/skills/`)
adapted to `merc-verified`'s constraints. It is the source of truth for Lean proofs in
`MercVerified/`. (For Aeneas-independent code in `MercLib/`, see the `lean-conventions` skill.)

### `merc-verified`-specific differences from upstream Aeneas docs

1. **No `native_decide` in headline proof cones.** `lake comparator` loads constants at the
   exported level and panics on `native_decide`'s auxiliary axiom (see the `ci` skill). Use
   `decide` or direct proofs instead of `native_decide`.
2. **Default `loop` combinator mode.** `merc-verified` currently invokes Aeneas without
   `-loops-to-rec`, so Rust loops translate to `Aeneas.Std.loop` (proved with `loop.spec_decr_nat`
   / `loop.spec`), not recursive `partial_fixpoint` functions. Use `step`/`step*` inside loop
   bodies and helper functions.
3. **`@[irreducible]` External models.** `TypesExternal.lean` and `FunsExternal.lean` define
   models (never `axiom`s). Function models are marked `@[irreducible]` after their spec theorems;
   `FunsExternalSpecs.lean` may unfold them to prove spec theorems, while `MercVerified/*/Proofs/`
   must **never** unfold them directly.

---

## Specification Pattern (`@[step]`, `⦃ ... ⦄`, `WP.spec`)

Prefer Aeneas's weakest-precondition spec style for translated Rust functions and loop helpers:

```lean
/-- **Spec theorem for `crate::module::my_fn`.** Concise summary of what it proves. -/
@[step]
theorem my_fn.spec (x : Usize) (s : Slice Usize) (hx : x.val < s.length) :
    my_fn x s ⦃ (res : Usize) (s' : Slice Usize) =>
      s'.length = s.length ∧ res.val = s.val[x.val]!.val ⦄ := by
  unfold my_fn
  step*
  · agrind
```

- Tag reusable specs with `@[step]` (or `@[local step]` for `private` helpers inside `Proofs/`).
  Remember proof modules export only headline theorems (see the `lean-conventions` skill): helper
  specs in `Proofs/` must be `private` with `@[local step]`.
- Always annotate result binder types in `⦃ (res : T) => ... ⦄` and decompose tuple results
  directly in the binder (`⦃ (a : A) (b : B) => ... ⦄`) instead of projecting `.1` / `.2`.
- Use `∃ (hlen : ...), ...` instead of `∧` when a later conjunct depends on an earlier one to
  type-check.
- For backward continuations (`&mut` return values), decompose `(val : T) (back : T → ...)` and
  specify both `val` and `∀ z', ... (back z')`.
- Use `WP.spec_mono` to wrap a raw loop `spec_gen` into a clean public spec.
- **Postcondition quality:** state functional correctness directly via abstraction/conversion
  functions (e.g., `toPos`, `absGoals`, `toLTS`), not decomposed intermediate existentials or
  weak structural-only properties. Preconditions on public functions must cover all documented API
  usages.

---

## Tactic Selection Hierarchy

> **Default tactic in `MercVerified/`: `agrind` first.** Try `agrind`, then `grind` (slower
> fallback), then `scalar_tac` (arithmetic/bounds). If `agrind` fails, try `simp [*]; agrind`.

| Goal shape | Try first | Fallback |
|---|---|---|
| Monadic Rust call (`let x ← f ...`) | `step` / `step*` | `step*?` (inspect via `lean_code_actions`), `step as ⟨x, h⟩`, `step with thm` |
| `loop body init` | `apply loop.spec_decr_nat (measure := ...) (inv := ...)` | `loop.spec` (general well-founded measure) |
| Arithmetic / scalar bounds (`Usize`, `U32`, `Slice.length`) | `agrind` | `grind`, `scalar_tac`, `scalar_tac +nonLin`, `simp_scalar` |
| Bitwise (`&&&`, `|||`, `^^^`, `>>>`, `<<<`) | `bv_tac N` / `bvify N; bv_tac N` | Reverse lift: `have h : ... := by bv_tac N; natify at h; simp_scalar at h`; simplify shifts (`>>>` → `/ 2^n`, `<<<` → `* 2^n`) |
| Modular equivalence | `zmodify` + `ring`/`simp` | `zify` + `Int.mul_emod` |
| List / Slice / Vec get/set | `agrind`, `simp_lists` | `grind`, `#setup_aeneas_simps`, `Slice.getElem!_Nat_eq` |
| Congruence | `fcongr N` | `fcongr` + proof irrelevance for `HEq` (`≍`) |
| If-then-else / Bool / Conjunction | `simp_ifs`, `simp_bool_prop`, `split_conjs` | `split`, `tauto` |
| Concrete small computation | `decide` | Explicit rewrite chain (never `native_decide` in headline cones) |

### Scaffolding Workflow (`step*` and `split_conjs`)

1. **Register repeated constants first.** After `step*`, scan residual goals. If 3+ goals need
   `simp [CONST]; solver` (or `have h : CONST.val = N := by simp`), register `CONST` with
   `@[simp, scalar_tac_simps, agrind =, grind =]` and re-run `step*` before writing manual branches.
2. **Immediately scaffold `· agrind`** for every open sub-goal after `step*`, `split_conjs`,
   `split`, or `cases` — never use `all_goals` or `<;>` to bulk-close them.
3. **Fix failing `· agrind` branches one by one** using `lean_goal` and `lean_multi_attempt`.
4. **Watch `attribute [local agrind]` cost:** `step*` runs `agrind` on every precondition, so
   verify adding a `[local agrind]` lemma does not slow down `step*`. (`simp_scalar_simps` and
   `simp_lists_simps` are simp-based and safe to activate locally.)
5. **Structure field projections:** if `step*` stalls on `(Struct p).field`, add a
   `@[simp, step_simps]` unfolding lemma and run `simp only [step_simps]; step*`.
6. **Report misbehaving tactics.** If `step`, `agrind`, or `scalar_tac` fails on a goal it should
   clearly handle (e.g., an `@[step]` lemma is registered and matches), report it to the user
   instead of building brittle workarounds.

---

## Banned Tactics and Patterns in `MercVerified/`

Zero exceptions in `MercVerified/` (apply to `Proofs/` and helper lemmas alike):

| Banned | Why | Use instead |
|---|---|---|
| `omega`, `linarith`, `nlinarith` | No knowledge of Aeneas scalars (`Usize.max`, `.val`), `Slice.length`, `Vec.length` | `agrind` > `grind` > `scalar_tac` (`+nonLin` / `simp_scalar`) |
| `congr N` (bare `congr`) | Default transparency WHNF-unfolds large/looping Aeneas bodies → heartbeat timeout | `fcongr N` (reducible transparency) |
| `all_goals tactic` | Forces all goals into one elaboration unit, destroying incrementality | Focused `· tactic` blocks (one per goal) |
| `step* <;> tactic` (or slow-LHS `<;>`) | Replays full `step*` on every edit to the RHS tactic | `step*` followed by `· tactic` per goal |
| `cases x with \| Foo => ...` | Named constructor arms elaborate as one unit | `cases x with` then `· ... -- Foo` per branch |
| `set_option ... in` inside `by` block | Breaks incrementality for everything below `in` | Put `set_option ... in` **before** the `theorem` declaration only |
| `set_option maxRecDepth ...` | Masks simp loops / bad proof structure | Diagnose the simp loop (e.g., replace `scalar_tac` with `agrind`) |
| `unfold Aeneas.*` / `Std.*` / `core.*` / `alloc.*` | Brittle; indicates a missing stdlib lemma | Search Aeneas stdlib with `lean_local_search`, or state a `private` helper lemma |
| Unfolding `FunsExternal.lean` models in `Proofs/` | Breaks abstraction over External models | Use or add a spec theorem in `FunsExternal.lean` / `FunsExternalSpecs.lean` |
| `partial_fixpoint_induct` | Explicit motive + sorry'd `admissible` (partial correctness only) | `loop.spec_decr_nat` (or `unfold` + `split` + `step` + `termination_by` if `-loops-to-rec`) |
| `def foo := sorry` | Makes downstream statements vacuously true | Always write concrete definitions |
| Converting `sorry` → `axiom` or axiomatising transparent functions | Hides proof obligations | Prove via fold decomposition, or leave `sorry` and report |
| `simp_all` in large Aeneas contexts | Slow and silently drops needed hypotheses | `agrind` or `simp [*]` / `simp [h1, h2]` |
| Large `simp only [...]` with generated model names | Fragile across Aeneas regenerations | `simp [*]` or targeted rewrites (OK in pure math specs) |
| `(by cases p <;> simp_all ...)` in theorem type signatures | Severe kernel slowdown (6× measured) on every call site | `get_elem_tactic` override with `agrind`, helper lemma, or `(by agrind)` |

---

## Function Decomposition (Fold Theorems)

When a translated function has **> 10 monadic steps**, **> 30 lines** of generated Lean, or leaves
**> 15 residual goals** after `step*`, decompose it rather than raising `maxHeartbeats` or using
bulk tactics:

1. Extract a contiguous phase into a `private def phase_helper`.
2. Prove a `private theorem fold_phase_helper` with `simp only [phase_helper, bind_assoc_eq, bind_tc_ok, pure]`.
   - **Curried continuation required:** when `phase_helper` returns a tuple `(A × B)`, the
     continuation `f` MUST be curried (`f : A → B → Result α`, `f a b`), NOT `f : A × B → Result α`
     (the tuple form silently fails to match in `simp`).
   - **Non-vacuity & test:** LHS and RHS must differ (never `rfl`); verify in an `example` that
     `simp only [fold_phase_helper]` actually rewrites the parent function.
3. Prove a `@[local step]` functional-correctness spec for `phase_helper`, then rewrite the parent
   function with `simp only [fold_phase_helper]` and `step*`.

---

## Loops (`loop.spec_decr_nat`)

Write a separate `private` spec theorem for every `_loop` function (with arbitrary start state +
invariant), then wrap it for the enclosing function via `WP.spec_mono`:

- Inside `loop.spec_decr_nat` bodies, **prefer `agrind` over `scalar_tac` throughout** to avoid
  simp loops in large invariant contexts.
- Avoid early `cases` on parameters before `step*` (duplicates the whole proof); split locally in
  residual sub-goals or register `[local agrind]`.
- Extract complex sub-proofs (15+ lines of arithmetic) and recurring index bounds (3+ occurrences)
  as standalone `private` helper lemmas.

---

## Performance, Reactivity, and Profiling

- **`maxHeartbeats`**: default 200K may be too low for large functions (1M baseline is fine), but
  **must stay < 8M**. Above 8M means the proof needs fold decomposition or helper extraction.
- **Wall-clock target**: **< 60s** per proof AND **< 60s** per file (measured in isolation with
  `time lake env lean <file>` from `lean/`). Keep files modular (~one big Rust function or a few
  small ones per file).
- **Interactive reactivity**: **< 0.5s** to add a tactic at the end of a proof. Extract multi-line
  or 3+ inline `(by ...)` arguments of `exact`/`apply`/`refine` into `have` checkpoints; use
  `refine ⟨..., ?_, ?_⟩` + `·` instead of giant `exact ⟨..., by ..., by ...⟩` terms.
- **Profiling trap**: `set_option trace.profiler true in` measures **tactic execution only**, NOT
  kernel type-checking of the generated proof term (which can dominate by 100×). If the LSP stalls
  on the last proof line and `theorem` header, kernel replay is the bottleneck — extract helper
  lemmas to shrink proof terms. Measure true wall-clock time with:
  ```lean
  elab "measure" t:tactic : tactic => do
    let start ← IO.monoNanosNow
    Lean.Elab.Tactic.evalTactic t
    let stop ← IO.monoNanosNow
    IO.eprintln s!"[measure] {(stop - start) / 1000000}ms"
  ```
- **Sorry'd proofs must be fast**: leave plain `sorry` with a comment sketch, never `step*` before
  `sorry`.

---

## External Models (`TypesExternal.lean` and `FunsExternal.lean`)

- Replace every `axiom` in `TypesExternal_Template.lean` and `FunsExternal_Template.lean` with a
  hand-written model (`structure` / `inductive` / `def`), citing its Rust file and line numbers.
- **Never use `partial`** (opaque — cannot be reasoned about; use `partial_fixpoint` for recursive
  `Result` models if ever needed).
- **Never use `private`** on template declarations (they must be exported to `Types.lean`/`Funs.lean`
  and reachable by `FunsExternalSpecs.lean`).
- Mark model function `def`s `@[irreducible]` (after their spec theorems in `FunsExternal.lean`),
  and prove all specs as `theorem`s so `Proofs/` never unfold model internals.
- Leave unspecified Rust behaviour unspecified (`Classical.choose` / `Classical.choice`). Model Rust
  panics as `fail .panic`.
