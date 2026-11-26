# Bug: malformed `call`/`call_mut`/`call_once` axiom when the underlying function is opaque due to a translation failure

**Status:** fixed in Aeneas `69280e07e`, as far as a minimal crate can tell.
The opaque function's `call_once` is now a correct `def` that calls the
function's axiom. What still fails is the `call_mut` of every `()`-returning
function item, opaque or not, which is
[`../call_mut-missing-output-wrapper/`](../call_mut-missing-output-wrapper/).

**Symptom:** the generated Lean does not fail translation (`aeneas` exits 0),
but the emitted code does not type-check (`lake build` / any Lean
typechecker rejects it) with a "Type mismatch" error on a `call_once`/
`call_mut`/`call` field.

**Found in:** `merc_reduction::signature_refinement::run_worklist_loop`,
via `TimeProgress::new(log_signature_refinement_progress, 5)` (a bare
top-level `fn`, not a closure, passed as a generic `F: Fn(T) + Send + Sync +
'static` argument to `merc_io::progress::TimeProgress::new`, an
opaque/external constructor from an un-included crate).

## The bug

`log_signature_refinement_progress` itself becomes opaque, because its body
calls the `log` crate's `info!` macro, which Aeneas cannot translate (a
separate, already-documented limitation - see the doc comment on
`log_signature_refinement_progress` in `signature_refinement.rs`). That part
is expected and fine on its own.

The problem is what Aeneas emits for `log_signature_refinement_progress`'s
`Fn`/`FnMut`/`FnOnce` instance (needed because it's used as a generic `Fn`
argument) once the function itself is opaque. In `FunsExternal_Template.lean`:

```lean
axiom merc_reduction.signature_refinement.log_signature_refinement_progress
  : (Std.Usize × Std.Usize) → Result Unit

axiom P.Insts.CoreOpsFunctionFnOnceTuplePairUsizeUsizeTuple.call_once
  :
  (Std.Usize × Std.Usize) → Result Unit → (Std.Usize × Std.Usize) →
    Result Unit
```

That `call_once` axiom takes **three** arguments (curried):
`Usize×Usize`, then `Result Unit`, then `Usize×Usize`, returning `Result Unit`.
But the trait instance built from it, in `Funs.lean`, needs `call_once` to be
`Self → Args → Result Output` - i.e. **two** arguments, the first one being a
*function value* of type `Self = (Usize×Usize) → Result Unit`:

```lean
def P.Insts.CoreOpsFunctionFnOnceTuplePairUsizeUsizeTuple :
  core.ops.function.FnOnce ((Std.Usize × Std.Usize) → Result Unit)
  (Std.Usize × Std.Usize) Unit := {
  call_once := P.Insts.CoreOpsFunctionFnOnceTuplePairUsizeUsizeTuple.call_once
}
```

It looks like the axiom generator flattened/duplicated the opaque function's
own `(param) -> (return)` signature into the front of the `call_once`
axiom's parameter list, instead of treating `Self` as a single opaque
function-typed parameter (which is exactly what happens correctly when the
function is transparent, or made opaque via an explicit `--opaque` config
entry rather than falling back to opaque after a real translation failure -
see "What we tried" below).

This looks related to - possibly the same underlying defect as -
[`../call_mut-missing-output-wrapper/`](../call_mut-missing-output-wrapper/):
that one's minimal repro shows Aeneas also gets `call_mut`'s return type
wrong (`Result Self` instead of `Result (Output × Self)`) for an ordinary
*transparent* closure. Here the function is additionally opaque, and the
generated axiom is more badly mangled (extra flattened parameters, not just
a missing tuple wrapper) - but both point at the same synthesis step
(building `Fn`/`FnMut`/`FnOnce` instances for a *concrete* Self type, as
opposed to a generic `F: FnMut(..)` dictionary parameter) getting the shape
wrong.

## Reproducing

```sh
python3 issues/malformed-fn-instance-when-opaque/repro.py
```

The script uses probe `p5_opaque_unit_fn_item` from
[`../aeneas_probe.py`](../aeneas_probe.py): a function item whose body Aeneas
cannot translate (a `return` inside nested loops), passed through a generic
`Fn` bound:

```rust
pub fn log_progress(p: (usize, usize)) {
    let v = [p.0, p.1];
    for i in 0..2 { for j in 0..2 { if v[i] == j { return; } } }
}
pub fn apply<F: Fn((usize, usize))>(f: F, n: usize) { f((n, n)) }
pub fn run(n: usize) { apply(log_progress, n) }
```

It reports the bug as reproduced if the generated code declares
`call_once` as an `axiom`. With `69280e07e` it does not: `log_progress`
becomes an axiom, and `call`, `call_mut` and `call_once` are `def`s that call
it. Only `call_mut` has the wrong type.

The earlier `repro.sh` drove the real merc source. It no longer reached this
bug: merc now passes a wrapper (`new_worklist_progress`, see below) instead of
the bare function, and without the `lean` feature merc fails earlier, on
`impl Iterator` in the `LTS` trait.

### Earlier attempts at a minimal crate

Before `69280e07e`, small crates reproduced only related bugs:

- A bare `fn` passed to a **transparent** generic `Fn` consumer, or one made
  opaque with an explicit `--opaque` entry, produced a correct standalone
  `call`/`call_mut`/`call_once` helper `def`.
- A bare `fn` that became opaque because of a real translation failure in a
  from-scratch crate hit other bugs: "Dynamic trait types are not supported
  yet" for `Box<dyn Fn>`, or a `sorry` fallback instead of an axiom.

## Fix used upstream

Not fixed at the Rust level (there's no reasonable way to avoid needing an
`Fn` instance for a function that has to stay opaque). Instead, restructured
the call site so the value passed to `TimeProgress::new` is never *directly*
a bare top-level `fn` at the point Aeneas needs to build the instance -
wrapping it in a closure moves the problem to the different (but related,
also buggy - see
[`../call_mut-missing-output-wrapper/`](../call_mut-missing-output-wrapper/))
`call_mut` shape defect, which was in turn fixed by pulling the whole
`TimeProgress::new(...)` call into its own non-generic function
(`new_worklist_progress` in `crates/reduction/src/signature_refinement.rs`).
