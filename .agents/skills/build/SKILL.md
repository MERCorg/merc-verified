---
name: build
description: Build and test commands for the Lean and Rust projects. Use when the user asks to build, check proofs, run tests, or verify the project compiles.
---

## Build Commands

The Lean commands run from `lean/`, the others from the repository root.

```bash
# --- From lean/ ---

# Build everything (checks all Lean proofs; default targets are MercVerified and MercLib)
lake build

# Build one module and its dependencies (faster when checking a single file)
lake build MercLib.Theory.Graph.Proofs.Scc_Proofs

# Run the MercLib tests (MercLibTest/)
lake test

# Build the MercVerified statement tests (MercVerifiedTest/)
lake build MercVerifiedTest

# Measure elaboration time of a single file in isolation (target: < 60s)
time lake env lean MercVerified/Sabre/Proofs/Positions_Proofs.lean

# Check headline theorems (statements and axioms) against the human-vetted challenges
lake comparator --config comparator.json                # MercLib
lake comparator --config comparator_MercVerified.json   # MercVerified

# Check the exported API against EXPORTS.md (`--write` regenerates it for review)
lake env lean --run ../scripts/CheckExports.lean

# Check External models (zero axioms, template coverage, @[irreducible], no template imports)
lake env lean --run ../scripts/CheckExternal.lean

# --- From the repository root ---

# Delegate one `sorry` to an opencode instance and check the result (see the delegate-proofs skill)
python scripts/opencode/delegate_proof.py lean/<Proofs file> <declaration> [hint]

# Build just the Rust crate
cd verified && cargo build

# Run Rust tests
cd verified && cargo test
```