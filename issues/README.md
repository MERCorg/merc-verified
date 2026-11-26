# Aeneas/Charon bugs hit while adapting `merc`

Each subfolder is one Aeneas/Charon translation bug found while making
`MercVerified/Code/` translate from `3rd-party/merc`. It has a `README.md`
describing the bug and the Rust-level workaround used in merc, and a
`repro.py` that reproduces it with the Aeneas in `3rd-party/aeneas`.

Status as of Aeneas `69280e07e` (2026-11-26).

| Bug | Status | Symptom |
|---|---|---|
| [`lifetime-blocks-pop-loop`](lifetime-blocks-pop-loop/) | open | An unused reference to a cross-crate type with a lifetime parameter breaks `while let Some(_) = vec.pop()` ("Could not match the contexts"). |
| [`iterator-map-collect`](iterator-map-collect/) | open | `.map(f)` produces Lean code that uses a `map` field the Lean `Iterator` structure does not have. Our local patch for it is not upstream. |
| [`call_mut-missing-output-wrapper`](call_mut-missing-output-wrapper/) | open | For a closure or function item returning `()`, used through a generic `FnMut`/`Fn` bound, `call_mut` returns `Result Self` instead of `Result (Unit × Self)`. |
| [`malformed-fn-instance-when-opaque`](malformed-fn-instance-when-opaque/) | fixed in `69280e07e` | A function item that became opaque got a malformed `call_once` axiom. Only the `call_mut` bug above remains. |
| [`nested-while-loops`](nested-while-loops/) | mostly fixed in `69280e07e` | Sequential loops were extracted as nested loops, so `return` in them failed. A variant with returns in two of three loops still fails ("Breaks to outer loops are not supported yet"). |
| [`iter-mut-loop-then-loop`](iter-mut-loop-then-loop/) | open, new in `69280e07e` | A `for x in v.iter_mut()` loop with no other state, followed by another loop, produces Lean that does not typecheck. |

## Running the reproductions

All scripts need `3rd-party/aeneas` built (`charon/bin/charon` and
`bin/aeneas`) and `lake build` run at the repository root, because they
typecheck the generated code with `lake env lean`. They work in a temporary
copy, so they leave the repository untouched.

```sh
python3 issues/lifetime-blocks-pop-loop/repro.py   # one bug
for f in issues/*/repro.py; do python3 "$f"; done  # all bugs
```

A `repro.py` exits with 0 if the bug still reproduces and with 1 if it does
not, so after an Aeneas update a non-zero exit means "check whether this is
fixed".

## Probe catalogue

[`aeneas_probe.py`](aeneas_probe.py) holds a catalogue of single-function
crates, one per Rust pattern that merc needs, each with the result expected
from the current Aeneas (`works`, `axiom`, `lean-error`, `aeneas-error`, ...).
They back the status tables in
[`docs/aeneas-upstream-plan.md`](../docs/aeneas-upstream-plan.md). After an
Aeneas update, run

```sh
python3 issues/aeneas_probe.py        # takes about 1.5 minutes
```

and update the expectations and the plan for every probe marked `CHANGED`.
`--keep DIR` keeps the generated crates and Lean files for inspection, and
`-v` prints the log of every changed probe. The `repro.py` scripts reuse some
of these probes.
