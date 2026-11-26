# Bug: `.map(f).collect()` references undefined Lean identifiers (`Iterator.map.default`, `Map.Insts...Iterator`)

**Status:** open as of Aeneas `69280e07e`. We had a local Aeneas patch that
adds `map` to the Lean `Iterator` model (`Iter.lean` and
`ExtractBuiltinLean.ml`), with which `.map(f).collect()` translated and
typechecked. It was never upstreamed and lives only on the
`mlaveaux/feature/iter` branch of `3rd-party/aeneas` (commit `a4daa8547`), so
updating Aeneas to upstream `main` brought the bug back. Rebasing it onto
`69280e07e` conflicts only in the generated `src/extract/ExtractBuiltinLean.ml`,
which `make extract-lean-std` regenerates.

**Symptom:** `aeneas` succeeds (with a warning), but the generated Lean
references identifiers that don't exist in the Aeneas Lean standard library,
so it fails to elaborate (`unknown identifier`).

**Found in:** `BlockPartition::new`'s original body in `merc` (before it was
rewritten as manual index loops - see "Fix used upstream"), and anywhere
`.collect()` is preceded by `.map(...)` (or any other iterator adapter -
`.filter()`, `.zip()`, etc. presumably hit the same wall, not just `.map()`)
rather than iterating a bare `Range`/`RangeInclusive`, which Aeneas
special-cases and handles fine.

## The bug

The Lean backend's `Iterator` structure
(`3rd-party/aeneas/backends/lean/Aeneas/Std/Core/Iter.lean:93`) only models
`next`/`step_by`/`enumerate`/`take`:

```lean
structure core.iter.traits.iterator.Iterator (Self : Type) (Self_Item : Type)
  where
  next : Self → Result ((Option Self_Item) × Self)
  step_by : Self → Usize → Result (core.iter.adapters.step_by.StepBy Self) := ...
  enumerate : Self → Result (core.iter.adapters.enumerate.Enumerate Self) := ...
  take : Self → Usize → Result (core.iter.adapters.take.Take Self) := ...
  -- TODO: collect
```

There's no `map` field, and the `-- TODO: collect` comment confirms `collect`
isn't modelled as part of the structure either (there is a separate
`Iterator.collect.default` *function*, but it needs a real `Iterator`
instance for whatever type it's collecting *from*).

`.map(f).collect()` on a slice iterator needs a reified `Iterator` instance
for the adapter type `core.iter.adapters.map.Map<I, F>` - and the generated
code calls two things that don't exist anywhere in the Lean library:

- `core.iter.traits.iterator.Iterator.map.default` (no such definition exists
  in `Iter.lean` at all - only `step_by.default`/`enumerate.default`/`take.default`
  do)
- `core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator` (the
  `Map` *type* is defined, as a plain data holder, but no `Iterator` instance
  for it is)

Both would fail Lean elaboration with "unknown identifier".

## Reproducing

```sh
python3 issues/iterator-map-collect/repro.py
```

`aeneas` itself only warns:

```
[Warn] When retrieving the builtin information for trait decl 'core::iter::traits::iterator::Iterator', could not find the information for item 'map'.
```

With Aeneas `69280e07e`, Lean then fails with

```
error: `map` is not a field of structure `core.iter.traits.iterator.Iterator`
```

The same happens for `Vec::extend((a..b).map(..))` (probe `p9_extend_map` in
[`../aeneas_probe.py`](../aeneas_probe.py)).

## Fix used upstream

Avoid `.map(f).collect()` (and other adapter-returning iterator methods)
entirely in any Charon-included code; use a manual index loop with
`Vec::with_capacity` + `push` instead. See `BlockPartition::new` in
`crates/reduction/src/block_partition.rs` for the fix as originally applied,
and the comment on `intern_slice`/`count_block_occurrence` and elsewhere in
`crates/reduction/src/signature_refinement.rs` for the same pattern repeated
throughout. Bare `Range`/`RangeInclusive` iteration (`for i in 0..n`) and its
own `.collect()` are unaffected (Aeneas special-cases them without needing a
reified `Iterator` instance).
