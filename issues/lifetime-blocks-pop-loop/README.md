# Bug: an unused reference to a cross-crate type with an artificial lifetime breaks `while let Some(_) = vec.pop()`

**Status:** open as of Aeneas `69280e07e`.

**Symptom:** `[Error] Could not match the contexts` from the `aeneas` LLBC-to-Lean
backend, pointing at a `while let Some(x) = vec.pop() { .. }` loop that has
nothing to do with the offending parameter.

**Found in:** `merc_reduction::signature_refinement::run_worklist_loop`
(function signature: `fn run_worklist_loop<F, G, L, const BRANCHING: bool>(lts: &L, incoming: &IncomingTransitions, ctx: &mut WorklistContext<F, G>)`).
`incoming` is used deep inside the loop body (by callees), so this was only
found by systematic bisection of the whole function down to a no-op loop.

## Minimal repro

Two crates:

- `typesdep/`: defines `Tagged<'a>`, a struct with an explicit lifetime
  parameter whose only use is `PhantomData<&'a ()>` - it owns all its real
  data. No actual borrow is ever kept past construction (this mirrors the
  real `merc_lts::IncomingTransitions<'a>`, whose fields are all owned
  `ByteCompressedVec`s).
- `repro/`: a function taking an **unused** `&Tagged` parameter alongside an
  unrelated `&mut Vec<usize>`, looping over the vec with `.pop()`:

  ```rust
  pub fn run(_tagged: &Tagged, worklist: &mut Vec<usize>) {
      while let Some(_x) = worklist.pop() {}
  }
  ```

This fails to translate. Removing `_tagged`, or moving `Tagged`'s definition
into the `repro` crate itself, or dropping `Tagged`'s lifetime parameter, each
independently make it succeed - so the trigger needs all three of: a
**cross-crate** type, with an **explicit (even if effectively unused) lifetime
parameter**, referenced (even if never read) in a function with a `pop`-based
`while let` loop over something else.

## Reproducing

```sh
python3 issues/lifetime-blocks-pop-loop/repro.py
```

The script translates `repro/` (with `typesdep/` next to it) in a temporary
copy.

Expected: `Repro.lean` contains a real `def run`.
Actual:

```
[Error] Could not match the contexts
Source: 'src/lib.rs', lines 13:4-13:42
[Warn] Could not translate the body of function 'repro::run because of previous error
```

## Fix used upstream

`crates/lts/src/incoming_transitions.rs` in the `merc` submodule (branch
`feature/lean`): dropped `IncomingTransitions`'s lifetime parameter and its
`PhantomData<&'a ()>` field entirely - it was documentation-only, not a real
borrow, so this is a behavior-preserving change. Confirmed the same repro
above translates fine with `typesdep::Tagged`'s lifetime removed too.
