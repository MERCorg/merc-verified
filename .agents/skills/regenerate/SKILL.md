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