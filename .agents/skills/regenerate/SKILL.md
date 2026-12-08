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

Then update `MercVerified/Code/*External.lean` to implement any new external function stubs.

## Updating Aeneas

After moving the `3rd-party/aeneas` submodule to another commit, set the `rev` of the `aeneas`
requirement in `lean/lakefile.toml` to the same commit and run `lake update aeneas` from `lean/`:
the generated code and the Lean library it uses must come from the same Aeneas. The Lean library is
a git dependency rather than a path to the submodule because `lake comparator` sandboxes the build
and only sees `lean/`. CI (`update_aeneas.yml`) fails if the two commits differ. A local Aeneas
patch has to be pushed to a fork before `lean/` can use it.
