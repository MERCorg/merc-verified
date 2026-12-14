---
name: rust-conventions
description: Rust coding conventions for Aeneas-compatible code. Use when writing or editing `.rs` files in `verified/` or in the `3rd-party/merc` submodule that `verified/Cargo.toml` compiles through Charon.
---

## Rust Conventions

- Edition 2024. `#![forbid(unsafe_code)]` is enforced.
- Keep code Aeneas-compatible: no `async`, no trait objects, no raw pointers, no features Aeneas cannot translate.
- `snake_case` for functions/variables, `PascalCase` for types.
- `verified/Cargo.toml` itself has no interesting source - Charon's `[package.metadata.charon]` `include`/`exclude`/`opaque` lists there point at real code in the `3rd-party/merc` git submodule, and the translated crates are pulled in with `features = ["lean"]`. Editing Rust for this project almost always means editing files under `3rd-party/merc/crates/`, not `verified/`.

## Making an `opaque`-listed function transparent (translatable)

Several functions in `3rd-party/merc` are deliberately split into two implementations selected by the `lean` Cargo feature: the original, idiomatic Rust (`#[cfg(not(feature = "lean"))]`) and a rewrite using only patterns Aeneas can translate (`#[cfg(feature = "lean")]`) - find worked examples with `grep -rn 'feature = "lean"' 3rd-party/merc/crates`. To turn an `opaque`-listed function transparent:

1. **Never edit the existing definition in place.** Add `#[cfg(not(feature = "lean"))]` to it if it doesn't already have one, so it keeps compiling and running exactly as before for non-`lean` builds (benchmarks, the non-Aeneas test suite). The `lean`-feature rewrite is a new, separate `fn` with the same signature, not a modification of the original.
2. Write the `#[cfg(feature = "lean")]` rewrite avoiding whatever Aeneas can't handle: closures capturing `self` mutably (`.iter_mut().fold(...)`), custom `Iterator` impls (`Block::iter`/`iter_marked`/etc.) and adaptor chains (`.map()`, `.take_while()`, `.all()`), `impl Iterator` return types (return `Vec<T>` and iterate it with a plain `for x in vec` instead - `Vec`'s `IntoIterator`/manual index loops are fine), and `Vec::swap` (swap manually through two element accesses). If a dependency only has an iterator-returning version, add a `Vec`-returning one under its own `#[cfg(feature = "lean")]` the same way.
   **The `lean` variant must be the main code.** It computes exactly what the `not(feature = "lean")` function computes, by the same algorithm, step for step; it differs only in the constructs Aeneas cannot translate, each replaced by its direct equivalent (an iterator chain by the loop it stands for, a closure by its body). It must not change the data structure, the order of operations or the algorithm (for example, sorting instead of grouping through a `HashMap`). The theorems are about the `lean` variant, so every difference is a gap between what is proved and what merc runs. Put a comment on each `lean` variant naming the constructs it replaces.
   **Never adapt the Rust code to make a proof go through**, neither the `lean` variant nor the main one. A proof that fails on the code as it is means the statement is wrong (change it through the `spec-review` skill), the proof needs another argument, or merc has a bug, which is reported and fixed in merc's main code first and then mirrored in the `lean` variant.
3. Remove the function from `verified/Cargo.toml`'s `[package.metadata.charon] opaque` list.
4. Run **both** `cargo build` and `cargo test --features lean -p <crate>` from inside `3rd-party/merc` before regenerating - the lean rewrite is new code with no direct test of its own, so the existing test suite (run with the `lean` feature on) is what actually exercises it.
5. Regenerate with the `regenerate` skill. Watch for translation errors like "Continue to outer loops are not supported yet" - these mean the CFG shape (typically a `while` loop containing a `for` loop, with a `break`/early-exit placed *after* the inner loop) still isn't translatable; restructure so the exit check happens before any nested loop, e.g. turn a `while` + manual index decrement + trailing `if idx == 0 { break }` into a `for idx in (lo..hi).rev()` with the exit condition checked as the first statement in the loop body.
6. Downstream Lean proofs that treated the function as an opaque axiom (a hand-written boundary axiom in `MercVerified/Code/*External*.lean`; `grep -rn <fn_name> lean/MercVerified` finds its uses) need to change too: the axiom becomes provable by `unfold`-ing the real generated `def` instead.