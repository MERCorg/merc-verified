# Bug: `call_mut` of a `()`-returning closure or function lacks the output

**Status:** open as of Aeneas `69280e07e`. This is blocker 5 in
[`docs/aeneas-upstream-plan.md`](../../docs/aeneas-upstream-plan.md).

**Symptom:** Aeneas succeeds, but Lean rejects the generated `FnMut`
instance:

```
error: Type mismatch CoreOpsFunctionFnMutTuplePairUsizeUsizeTuple.call_mut
```

## The bug

When a closure or function item that returns `()` is used through a generic
`FnMut` or `Fn` bound, Aeneas generates its own `call_mut` for it. For a
closure that captures nothing, or a plain function item, that definition has
type

```lean
def ...call_mut (f : Self) (args : Args) : Result Self
```

but Lean's `core.ops.function.FnMut` structure needs
`Self → Args → Result (Output × Self)`, here `Result (Unit × Self)`. The `()`
output was dropped. Functions with a non-`()` output are fine (probe
`ok_fn_item_as_fn` in [`../aeneas_probe.py`](../aeneas_probe.py)).

Two minimal crates hit it (probes `p5_unit_zero_capture` and
`p5_unit_fn_item`):

```rust
pub fn apply<F: FnMut(usize)>(mut f: F, n: usize) { f(n) }
pub fn run(n: usize) { apply(|_i| {}, n) }
```

```rust
pub fn log_progress(p: (usize, usize)) { let _ = p.0 + p.1; }
pub fn apply<F: Fn((usize, usize))>(f: F, n: usize) { f((n, n)) }
pub fn run(n: usize) { apply(log_progress, n) }
```

## Reproducing

```sh
python3 issues/call_mut-missing-output-wrapper/repro.py
```

## Fix used upstream

merc's progress logging needs a `()`-returning function passed to
`TimeProgress::new`. The whole `TimeProgress::new(..)` call was moved into
its own non-generic function, `new_worklist_progress` in
`crates/reduction/src/signature_refinement.rs`, which is kept opaque in
`verified/Cargo.toml`. See also
[`../malformed-fn-instance-when-opaque/`](../malformed-fn-instance-when-opaque/).
