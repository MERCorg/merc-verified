# Bug: an `iter_mut` loop followed by another loop does not typecheck

**Status:** open. New in Aeneas `69280e07e`: this crate used to be a
"translates fine" control case for [`../nested-while-loops/`](../nested-while-loops/).

**Symptom:** Aeneas succeeds, but Lean rejects the generated code:

```
error: Application type mismatch: The argument back ...
```

## Minimal repro

[`repro/src/lib.rs`](repro/src/lib.rs):

```rust
pub fn run(a: &mut Vec<usize>, b: &[usize], c: &[usize]) -> usize {
    let mut total = 0usize;
    for x in a.iter_mut() { *x += 1; }
    for &x in b { total += x; }
    for &x in c { total += x; }
    total
}
```

The trigger is an `iter_mut()` loop whose only loop state is the iterator,
followed by another loop. The same `iter_mut` loop on its own, or with an
extra counter in its state, translates fine (probes `p10_iter_mut_alone` and
`p10_iter_mut_with_state` in [`../aeneas_probe.py`](../aeneas_probe.py)).

## The bug

The extracted loop function `run_loop0` returns only the loop's backward
function, of type `IterMut Usize → IterMut Usize`. `run` then passes that
function to the backward function of `iter_mut`, which expects an
`IterMut Usize`:

```lean
let back ← run_loop0 iter (fun im => im)
...
let s1 := iter_mut_back back   -- `back` is a function, not an iterator
```

It looks like a slip in the new sibling-loop extraction (see [`../nested-while-loops/`](../nested-while-loops/)):
when the loop returns nothing but the backward function, the caller does not
apply it.

## Reproducing

```sh
python3 issues/iter-mut-loop-then-loop/repro.py
```

## Workaround

Not hit by `verified/` today. If needed: give the loop extra state (for
example a counter), iterate by index (`for i in 0..a.len() { a[i] += 1; }`),
or move the loop into its own function.
