---
name: ci
description: CI workflow descriptions for merc-verified. Use when the user asks about CI, GitHub Actions, lean_action_ci.yml, or update_aeneas.yml workflows.
---

## CI

The workflows in `.github/workflows/` define what CI runs; read the one you need. The checks have local equivalents in the `build` skill. What the files do not say:

- Every headline theorem must be proved with exactly the statement of its `sorry` challenge in `Challenges/`, using only the permitted axioms. The exported API must match the human-vetted `EXPORTS.md` (see the lean-conventions skill).
- The comparator loads constants at the exported level. A `native_decide` (or any `nativeEqTrue`) in a headline's dependency cone creates an auxiliary axiom `…._native.decide.ax_i_j` that the comparator cannot find, and it panics. Keep native decision procedures out of proofs that headlines depend on.
- `update_aeneas.yml` regenerates `MercVerified/Code/` and fails if the result differs from what is checked in, so commit the regenerated code after changing Rust sources (see the `regenerate` skill).
