---
name: regenerate
description: Regenerate Lean code from Rust sources using Charon and Aeneas. Use when the user asks to regenerate `MercVerified/Code/`, rerun Aeneas, or update generated Lean after changing `verified/`.
---

## Regenerating Code from Rust

Run from the repository root after changing `verified/` source:

```bash
# Step 1: Compile Rust → LLBC (produces verified/verified.llbc)
cd verified
../3rd-party/aeneas/charon/bin/charon cargo --preset=aeneas
cd ..

# Step 2: Translate LLBC → Lean (outputs to lean/MercVerified/Code/)
./3rd-party/aeneas/bin/aeneas -split-files -backend=lean -dest=lean -subdir=MercVerified/Code ./verified/verified.llbc

# Step 3: Strip absolute paths from generated `Source:` comments (avoids
# machine-specific diffs; CI does this too before comparing checked-in code)
python3 scripts/strip_source_paths.py
```

Then update `MercVerified/Code/TypesExternal.lean` and `MercVerified/Code/FunsExternal.lean` to
**model** any new declarations appearing in `TypesExternal_Template.lean` /
`FunsExternal_Template.lean`:
- Write a Lean model (`structure` / `inductive` / `def`) citing its Rust source file and line
  numbers — never leave new declarations as `axiom`, and never use `partial` or `private` on
  template declarations (see the `aeneas-proofs` skill).
- Leave unspecified Rust behaviour unspecified (`Classical.choose` / `Classical.choice`), and model
  Rust panics as `fail .panic`.
- Mark function models `@[irreducible]` (after their spec theorems) and prove spec theorems in
  `FunsExternal.lean` / `FunsExternalSpecs.lean`.
- After rebuilding from `lean/` (`lake build`), run `lake env lean --run ../scripts/CheckExternal.lean`
  to verify zero axioms, full template coverage with matching types, no template imports, and
  `@[irreducible]` on every external function model.
- Note: `merc-verified` currently runs Aeneas in default `loop` combinator mode (without
  `-loops-to-rec`), so existing proofs use `loop.spec_decr_nat`. Do not add `-loops-to-rec`
  without planning a campaign to migrate existing loop proofs.

## Updating Aeneas

After moving the `3rd-party/aeneas` submodule to another commit, set the `rev` of the `aeneas`
requirement in `lean/lakefile.toml` to the same commit and run `lake update aeneas` from `lean/`:
the generated code and the Lean library it uses must come from the same Aeneas. The Lean library is
a git dependency rather than a path to the submodule because `lake comparator` sandboxes the build
and only sees `lean/`. CI (`update_aeneas.yml`) fails if the two commits differ. A local Aeneas
patch has to be pushed to a fork before `lean/` can use it.
