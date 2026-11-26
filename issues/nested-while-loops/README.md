# Bug: sequential loops are translated as nested loops

**Status:** mostly fixed in Aeneas `69280e07e`. A smaller variant remains;
see "Remaining variant".

**Symptom (before `69280e07e`):** `[Error] Returns inside of nested loops are
not supported yet`, even though the function has no lexically nested loops,
only several loops one after another.

**Found in:** `merc_reduction::block_partition::BlockPartition::finish_partition_marked`,
which has four sequential `for` loops.

## The bug

Aeneas used to extract loop N+1 inside the exit branch of loop N, so the
generated code had `f_loop0_loop0` for the second loop. Three or more
sequential loops therefore became nested loops internally, and a `return` or
`break` in a later loop counted as a return from a nested loop. merc worked
around this by keeping at most two sequential loops per function.

Since `69280e07e`, sequential loops are extracted as sibling functions
(`f_loop0`, `f_loop1`, ...) called one after another from `f`. Four
sequential loops with a `break`, and a `return` in the first or the last of
two loops, all translate.

## Remaining variant

Three sequential loops where the second and the third contain a `return`
still fail:

```rust
pub fn run(a: &[usize], b: &[usize], k: usize) -> Option<usize> {
    let mut t = 0;
    for i in 0..a.len() { t += a[i]; }
    for i in 0..b.len() { if b[i] == k { return Some(i + t); } }
    let mut j = 0;
    while j < a.len() { if a[j] == k { return Some(j); } j += 1; }
    None
}
```

```
[Error] Breaks to outer loops are not supported yet
```

## Reproducing

```sh
python3 issues/nested-while-loops/repro.py
```

The script checks that four sequential loops translate (probe
`p11_four_seq_loops` in [`../aeneas_probe.py`](../aeneas_probe.py)), and
reproduces the remaining variant (probe `p7_seq_loops_two_returns`).

The earlier `repro.sh` drove the real merc source. It no longer reached this
bug: `finish_partition_marked` has since been split up in merc, and without
the `lean` feature merc fails earlier, on `impl Iterator` in the `LTS` trait.

## Fix used upstream

`finish_partition_marked` was split along its "compute the new block to swap
with" tail (the last two of its four loops), so that each function has at
most two sequential loops. See `BlockPartition::new_block_to_swap` in
`crates/reduction/src/block_partition.rs`. With `69280e07e` this split, and
the similar "every loop in its own helper" splits, are no longer needed,
except for functions with `return` in more than one later loop.

The related internal error in `process_marked_elements` ("Found an already
registered mapping: abs@N -> borrow@M") was never reduced to a small crate,
and that function was later restructured in merc, so its status is unknown.
