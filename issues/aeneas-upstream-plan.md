# Removing the `lean` feature from merc: status and upstream plan

Status as of 2026-11-26. Checked against upstream Aeneas `69280e07e`, which
is what `3rd-party/aeneas` now points to. The earlier check (2026-10-30, Aeneas
`de16f3c`) also included our local `Iterator::map` patch. That patch is not in
`69280e07e`; it lives only on the `mlaveaux/feature/iter` branch (commit
`a4daa8547`), so everything that relies on `.map(..)` is broken again until it
is rebased or upstreamed (see "Upstream changes still needed", item 0).

`3rd-party/merc` (branch `feature/lean`) has a `lean` cargo feature on
`merc_lts`, `merc_reduction`, `merc_refinement` and `merc_utilities`. It swaps
in Aeneas-translatable variants of about 120 `cfg(feature = "lean")` items.
This document lists which of those variants are now obsolete and which
upstream Aeneas/Charon changes are still needed before the feature can be
deleted.

## Method

Each workaround pattern is reduced to a single-function crate. The crates for
the patterns that matter today are in the probe catalogue in
[`issues/aeneas_probe.py`](../issues/aeneas_probe.py), together with the result
expected from the current Aeneas. Each crate is run through
`charon cargo --preset=aeneas` and `aeneas -backend=lean`, and the output is
typechecked with `lake env lean` from the repository root. A probe only counts
as working if Aeneas succeeds, Lean typechecks, and the generated file declares
no axioms, so the function is a real `def`.

After an Aeneas update, rebuild it and rerun the catalogue:

```bash
cd 3rd-party/aeneas && make build-dev
cd ../.. && lake build
python3 issues/aeneas_probe.py    # marks every probe whose result changed
```

The concrete bugs found along the way are written up in
[`issues/`](../issues/), each with a `repro.py`.

The probes are minimal, so the larger real functions may still fail, for
example when Aeneas merges contexts after a branch. Check every removal by
regenerating `verified/` (see the `regenerate` skill) and running
`lake build`.

## Workarounds that can be removed now

| Pattern that now works | `lean` code it makes unnecessary |
|---|---|
| `(0..n).collect()`, `vec![x; n]`. With the `map` patch (item 0 below) also `(0..n).map(StateIndex::new).collect()`, including a plain function such as `StateIndex::new` passed to `map`. | The `lean` variant of `BlockPartition::new`. The helpers `new_labels`, `new_states` and `new_counts` in `incoming_transitions.rs`. |
| `vec![a]` | The two `Vec::from([..])` in `signature_refinement.rs`. |
| `v[..n].to_vec()` | `copy_prefix` |
| `Vec::swap`, and two loops over a custom iterator such as `Block::iter` | The `lean` variant of `swap_blocks`. The original version should translate. |
| Any number of loops in a row (since `69280e07e` they are extracted as sibling functions `f_loop0`, `f_loop1`, ... rather than nested in each other), a `return` in one of them, nested loops without a `return`, a `break` after a nested loop, `.rev()` | The `new_block_to_swap` split, the "every loop in its own helper" splits, the `mark_backward_closure` rewrite, and the delegation to `strong_run_worklist_loop` / `branching_run_worklist_loop`. Exceptions: a `return` in two of the loops (item 7), and an `iter_mut` loop followed by another loop (item 9). |
| A conditional `resize` followed by indexing, and a `&mut` call inside `if BRANCHING` | `count_block_occurrence`, `maybe_mark_backward_closure` |
| A plain function passed as `F: Fn`, and a closure that calls a captured closure | The `\|args\| f(args)` wrapper, provided the function does not return `()` (item 5). This also removes one of the reasons for splitting `partition_marked_with`, but item 1 still applies. |
| `impl Iterator` returned from a free function or an inherent method, and an `FnOnce` closure that moves a value in and back out | No longer blocking by itself, provided the method is not a trait method (item 2). |

### Caveats

- **Proof churn.** Inlining a helper removes or renames its generated `def`.
  Several helpers are referenced from spec and proof files: for example
  `finish_partition_marked` (7 files), `mark_dirty_new_blocks` (6),
  `marked_elements_sorted` and `maybe_mark_backward_closure` (5 each), and
  `swap_blocks` and `is_trivially_partitioned` (3 each). Where a helper is a
  useful proof boundary, keep it and only remove the `cfg` duplicate, so that
  the default build uses the same helper.
- **No `@[step]` specs yet.** `Iterator.collect.default`,
  `FromIteratorVec.from_iter` and `Map::next` have real executable definitions
  but no `@[step]` specs, so proofs about `.map(..).collect()` need those
  first.

## Upstream changes still needed

Ordered by how much `lean`-only code each one unblocks, after item 0.

### 0. The `Iterator::map` patch

Our patch adds `map` to the Lean `Iterator` model and an `Iterator` instance
for `Map<I, F>` (`backends/lean/Aeneas/Std/Core/Iter.lean`,
`src/extract/ExtractBuiltinLean.ml`). Without it, `.map(..)` produces Lean code
that does not typecheck (`` `map` is not a field of structure
`core.iter.traits.iterator.Iterator` ``); see
[`issues/iterator-map-collect`](../issues/iterator-map-collect/). Rebasing
`mlaveaux/feature/iter` onto `69280e07e` conflicts only in the generated
`src/extract/ExtractBuiltinLean.ml`, which `make extract-lean-std` regenerates.

### 1. Closures that hold or take a `&mut`

A closure that captures a `&mut`, or that takes a `&mut` argument, generates a
`call_mut` of type `Result (Out × closure × (closure → closure))`. Lean's
`core.ops.function.FnMut` structure expects
`Result (Out × closure)`, so the instance does not typecheck.

This is the largest blocker. It affects:

- `ByteCompressedVec::update`, `map` and `fold`, and therefore the non-`lean`
  `IncomingTransitions` and parts of `LabelledTransitionSystem`.
- `iter_mut().fold(..)` in `partition_marked_with`.
- The partitioner and signature closures in `signature_refinement`, and the
  by-value threading of `SignatureBuilder`.

The fix is a `FnMut` model in the Lean backend that can carry backward
functions.

### 2. `impl Iterator` returned from a trait method

A trait method that returns `impl Iterator` makes Aeneas abort with
"Unimplemented" in `SymbolicToPureTypes.translate_fwd_ty`. This forces the
`Vec`-returning `LTS::outgoing_transitions` and `LTS::iter_states`, which
affects:

- `lts.rs` and `labelled_transition_system.rs`.
- `divergence_preserving.rs` (`rename_tau_self_loops`).
- The count and place helpers in `incoming_transitions.rs`.

A related Charon limitation: associated types with their own generic
parameters in the `merc_collections::Graph` trait do not work with
`--lift-associated-types`. That is the reason for the duplicated SCC
decomposition, topological sort, quotient, and
`tau_cycle_elimination_and_reorder` variants.

### 3. Generic method bounded by its own trait

A method such as `fn merge_disjoint<L: LTS<Label = Self::Label>>(self, other: &L)`
generates a trait structure that refers to itself, which the Lean kernel
rejects ("invalid occurrence of datatype ... being declared"). Fixing this
removes the `cfg` items in `lts.rs`, `refinement.rs` (`merge_lts`) and
`compare.rs`, and the need for `merge_disjoint_generic`.

### 4. Missing iterator models

These are the same kind of fix as the `map` patch:

- `.copied()` and `.cloned()` crash Aeneas with an internal error.
- `chain` now translates (it used to be a Lean error), but only as an axiom.
  `.cloned().chain(std::iter::once(..))` still fails because of `.cloned()`.
  These are needed for `DivergencePreservingLts::new` and the original
  `partition_marked_with`.
- `skip`, `filter`, `max_by_key`, `any`, `all`, `Vec::extend`,
  `sort_unstable_by_key` and `Vec::resize_with` translate, but only as axioms
  with no definition behind them, so nothing can be proved about them.

### 5. Unit-returning closure or function item

For a closure that captures nothing, or a plain function item, that returns
`()` and is used through a generic `FnMut`/`Fn` bound, the generated
`call_mut` returns `Result Self` instead of `Result (Unit × Self)`; see
[`issues/call_mut-missing-output-wrapper`](../issues/call_mut-missing-output-wrapper/).
This is why `new_worklist_progress` and the separate logging function exist.
It is likely a small fix in Aeneas's code generation. The related malformed
`call_once` axiom for an *opaque* function item
([`issues/malformed-fn-instance-when-opaque`](../issues/malformed-fn-instance-when-opaque/))
is fixed in `69280e07e`.

### 6. Function-pointer types

`PhantomData<fn() -> Tag>` fails with "Arrow types are not supported yet". This
is the only reason for the `cfg` in `merc_utilities::tagged_index`.

### 7. `return` inside nested loops

Still unsupported ("Returns inside of nested loops are not supported yet");
Aeneas drops the function body and emits an axiom. This blocks the rewrites in
`sort_topological_visit_hidden` and the SCC helpers.

Sequential loops no longer count as nested since `69280e07e`, but a function
with three sequential loops where two contain a `return` fails with "Breaks to
outer loops are not supported yet"; see
[`issues/nested-while-loops`](../issues/nested-while-loops/).

### 8. `HashMap` lookup and insert in a loop

A `match map.get(..) { Some(..) => .., None => { map.insert(..); .. } }` inside
a loop causes an internal error. This is relevant to `strong_intern_signature`
and `branching_signature_index`. `HashSet` translates only as axioms, but it is
only used in the debug duplicate check in `assert_valid`, which can stay
opaque.

### 9. `iter_mut` loop followed by another loop (new in `69280e07e`)

A `for x in v.iter_mut()` loop whose only state is the iterator, followed by
another loop, produces Lean code that does not typecheck: the caller passes the
loop's backward function to `iter_mut`'s backward function as if it were an
iterator. See [`issues/iter-mut-loop-then-loop`](../issues/iter-mut-loop-then-loop/).
`verified/` does not hit it today, but it matters when the "every loop in its
own helper" splits are removed. Workaround: iterate by index, or give the loop
extra state.

### 10. `while let Some(_) = v.pop()` next to a cross-crate type with a lifetime

Still fails ("Could not match the contexts"); see
[`issues/lifetime-blocks-pop-loop`](../issues/lifetime-blocks-pop-loop/). merc
avoids it by not giving `IncomingTransitions` a lifetime parameter, so this
does not block any `lean` code.

## Suggested order

1. Rebase and upstream the `map` patch (item 0), together with `@[step]` specs
   for `Iterator.collect.default` and `Map::next`. Report item 9 upstream; it is
   a regression in the new loop extraction.
2. Remove the workarounds in the first table from merc, regenerate
   `MercVerified/Code/`, and repair the affected proofs.
3. Fix the small upstream items: 5, 6, and the iterator models in 4. That
   removes the `tagged_index` `cfg`, the `DivergencePreservingLts::new`
   variant, `new_worklist_progress`, and most of the `lean` block in
   `block_partition.rs`.
4. Fix 2, 3 and 7. That removes the `Vec`-based `LTS` trait methods,
   `merge_disjoint_generic`, and the duplicated SCC, topological-sort and
   quotient code.
5. Fix 1, the hardest. That makes `ByteCompressedVec` and the closure-based
   signature refinement translatable, after which the `lean` feature can be
   deleted.

## Appendix: probe results

"Axiom" means Aeneas and Lean both succeed, but the call is translated as an
axiom with no model.

### Re-checked with `69280e07e`

These are the probes in [`issues/aeneas_probe.py`](../issues/aeneas_probe.py),
run on 2026-11-26.

| Probe | Pattern | Result |
|---|---|---|
| `p1_capture_mut_vec` | Closure capturing `&mut Vec` passed as `FnMut(usize) -> usize` | Lean error (item 1) |
| `p1_fnmut_mutref_arg` | `FnMut(&mut T)` called generically | Lean error (item 1) |
| `p1_iter_mut_fold` | `.iter_mut().fold(..)` with a closure capturing `&mut` | Lean error (item 1) |
| `p2_trait_impl_iter` | Trait method returning `impl Iterator` | Aeneas "Unimplemented" (item 2) |
| `p3_self_bounded` | Generic trait method bounded by its own trait | Lean kernel error (item 3) |
| `p4_copied` | `for x in v.iter().copied()` | Aeneas internal error (item 4) |
| `p4_cloned_chain_once` | `.iter().cloned().chain(once(..)).collect()` | Aeneas internal error (item 4) |
| `p4_chain` | `.chain(..)` | axiom (was a Lean error) |
| `p4_skip` | `.iter().skip(1)` | axiom |
| `p4_filter` | `.filter(..)` | axiom |
| `p4_max_by_key` | `.max_by_key(..)` | axiom |
| `p4_any_all` | `.any(..)`, `.all(..)` | axiom |
| `p4_extend` | `Vec::extend(0..n)` | axiom |
| `p4_sort_by_key` | `sort_unstable_by_key` | axiom |
| `p4_resize_with` | `Vec::resize_with` | axiom |
| `p5_unit_zero_capture` | Zero-capture closure through a generic `FnMut(usize)` | Lean error (item 5) |
| `p5_unit_fn_item` | `()`-returning function item through a generic `Fn` | Lean error (item 5) |
| `p5_opaque_unit_fn_item` | The same, with a body Aeneas cannot translate | body dropped (item 7), then Lean error (item 5); the malformed `call_once` axiom is fixed |
| `p6_phantom_fn` | `PhantomData<fn() -> T>` | Aeneas error (item 6) |
| `p7_return_nested` | `return` inside nested loops | Aeneas error, body dropped (item 7) |
| `p7_seq_loops_two_returns` | Three sequential loops, `return` in two | Aeneas error "Breaks to outer loops" (item 7) |
| `p8_hashmap_loop` | `HashMap` `get`/`insert` match in a loop | Aeneas internal error, body dropped (item 8) |
| `p9_map_collect` | `(0..n).map(closure).collect()` | Lean error (item 0; worked with the patch) |
| `p9_slice_map_collect` | `.iter().map(..).collect()` over a slice | Lean error (item 0; worked with the patch) |
| `p9_extend_map` | `extend((a..b).map(..))` | Lean error (item 0) |
| `p9_range_collect` | `(0..n).collect()` | works |
| `p10_iter_mut_alone` | `for x in v.iter_mut()` | works |
| `p10_iter_mut_with_state` | `for s in v.iter_mut()` with a local accumulator | works |
| `p10_iter_mut_then_loop` | `iter_mut` loop followed by another loop | Lean error (item 9, new) |
| `p11_four_seq_loops` | Four sequential loops, one with a `break` | works |
| `p11_loop_then_return_loop` | Two sequential loops, `return` in the second | works |
| `p11_return_loop_then_loop` | Two sequential loops, `return` in the first | works |
| `ok_vec_from_elem` | `vec![x; n]` | works |
| `ok_vec_swap_to_vec` | `Vec::swap`, `v[..n].to_vec()` | works |
| `ok_rev` | `.rev()` | works |
| `ok_fn_item_as_fn` | Plain function passed as `F: Fn` | works |

`lifetime-blocks-pop-loop` (item 10) needs two crates and is checked by its own
`repro.py` instead: still fails.

### Last checked with `de16f3c` and the `map` patch

Not re-run since 2026-10-30:

| Pattern | Result |
|---|---|
| `(0..n).map(fn item).collect()` | works |
| `vec![a]` | works |
| `.iter().enumerate()` over one field while indexing another | works |
| `impl Iterator` returned from a free function and consumed by the caller | works |
| `while` with a nested `for` followed by `break` | works |
| Closure that calls a captured generic closure | works |
| `for x in (a..b).map(move \|i\| self.v[i])` | works (needs the `map` patch) |
| `assert!` / `debug_assert!` with a formatted message | works |
| `Option::map(fn item)` | works |
| `slice.contains(..)` | works |
| Nested `for` loops without `return` | works |
| Conditional `resize` then index | works |
| `if CONST { f(&mut x) }` inside a loop | works |
| Closure built inside a `const`-generic function | Lean error (item 5) |
| Two loops over a custom `Iterator` impl | works |
| `for x in vec` (owned) | works |
| `drop(x)` | works (`core.mem.drop` is an axiom) |
| Closure `Fn(usize) -> usize` used as a permutation in a loop | works |
| `println!` | works |
| `FnOnce` closure moving a value in and returning it | works |
| `HashSet::insert` | axiom |
| `ByteCompressedVec::update`-style method taking `FnMut(&mut T)` | Lean error (item 1) |

Not probed: `log::info!`, and reborrowing a `&mut HashMap` whose keys borrow an
arena (the original reason for `strong_intern_signature`).
