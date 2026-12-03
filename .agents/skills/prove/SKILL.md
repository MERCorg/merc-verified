---
name: prove
description: lean-lsp MCP workflow, key tools, and definitions for interactive Lean proving. Use when writing or fixing Lean proofs, inspecting proof states, searching for lemmas, or verifying/checking a Lean file without a full `lake build`.
---

## AI Agent Workflow (lean-lsp MCP)

The `lean-lsp` MCP server (configured in `.mcp.json`, `scripts/opencode/opencode.json` and `.vscode/mcp.json`) supports interactive proving. Key tools:

- `lean_goal` — proof state at a cursor position (`status: complete` = done)
- `lean_diagnostic_messages` — compiler errors/warnings for a file
- `lean_multi_attempt` — test a list of tactics at a position without editing
- `lean_local_search` — find local definitions before guessing names
- `lean_leansearch` / `lean_loogle` / `lean_leanfinder` / `lean_hammer_premise` — search Mathlib/cslib (rate-limited; try `lean_local_search` first)
- `lean_verify` — axiom check + source scan for one theorem (see "Verifying a headline theorem" below)
- `lean_hover_info` / `lean_declaration_file` — type signature and source of a symbol
- `lean_file_outline` — token-efficient list of imports/declarations for a file
- `lean_code_actions` — resolved edits for `Try this` suggestions (`simp?`, `exact?`)
- `lean_run_code` — elaborate a standalone snippet (with its own imports), e.g. to test a counterexample
- `lean_build` — full `lake build` + LSP restart; slow (see below), use sparingly

This MCP does not edit files — use your own file-editing tools for that. All line/column numbers are 1-indexed, columns count characters.

With several open goals, or a proof that breaks into independent helper lemmas, split the work across `lean-prover` subagents and opencode instances: see the `delegate-proofs` skill.

## Checking a file — prefer `lean_diagnostic_messages` over `lake build`

`lake build` recompiles through Mathlib/cslib/Aeneas and can take several minutes even for a one-line change several layers downstream; it is not a reasonable way to check a single edit. Reach for `lean_diagnostic_messages` on the target file instead — the LSP has it (and its dependencies) already elaborated. Reserve `lean_build` for when imports or dependencies actually changed (diagnostics look stale, or a file references a name from a module that isn't imported yet). `lake build <Module.Name>` builds one module and its dependencies when you need a command-line check.

1. Run `lean_diagnostic_messages` on the target file (absolute path). No diagnostics means it elaborates cleanly.
2. To check a whole area, run it file-by-file in dependency order (follow the imports; each area's `Basic.lean` is an aggregator that imports everything) — an error upstream usually explains the downstream ones, so fix in that order. Spec files come before their `Proofs/` files.
3. Interpreting results:
   - `declaration uses 'sorry'` (warning) — an incomplete proof. Report it; do not treat the file as verified. In `Challenges/` every theorem is `sorry` by design; flag any other one.
   - `no goals to be solved` — delete the trailing tactics.
   - `unknown identifier`/`unknown constant` — the name is wrong or not in scope. Try `lean_local_search` first (this repo's own lemmas), then `lean_loogle`/`lean_leansearch` for cslib/Mathlib. A `private` name from another module is only visible through `import all`.
   - Errors that only appear after an import edit may be stale — that's the case for `lean_build`.

## Verifying a headline theorem

Per the lean-conventions skill's spec/Proofs/challenge split, headline theorems are re-stated with `sorry` in `Challenges/` and checked in CI by `lake comparator` (statement and axioms). `lean_verify` with the fully qualified name is the interactive-session equivalent — it confirms the theorem depends on no `sorry` or unexpected axiom before you commit to a proof being "done":

```
lean_verify(file_path=".../MercVerified/Refinement/Proofs/Refinement_Proofs.lean", theorem_name="MercVerified.Refinement.Proofs.strong_bisim_sigref_correct")
```

Only scans the given file, not its imports, so run it on the file that actually declares the theorem. Permitted axioms are `propext`, `Classical.choice`, `Quot.sound`, and for `MercVerified` the Aeneas boundary axioms listed in `comparator_MercVerified.json`. Before calling a headline done, run the matching `lake comparator --config ...` (see the `build` skill): it also catches a statement that drifted from its challenge.

## Accepting a proof

A proof, whoever wrote it, counts as done only after this audit. Run it on the diff of the work,
not on the worker's report.

1. No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe` or
   `set_option debug.*` was added: `git diff -U0 -- '*.lean' | grep -E '^\+.*\b(sorry|admit|axiom|native_decide|implemented_by|extern|unsafe)\b'`.
2. No placeholder definition was added to make a goal go away: a `def` that is `True`, a constant,
   an `opaque`, or a `Classical.choose` of something that was never proved to exist.
3. The human-vetted files did not change, unless that change was the task: `git diff --stat --
   Challenges comparator*.json EXPORTS.md` (from `lean/`) and the spec files of the area. A changed statement is
   a contract change and goes to the user (see the `spec-review` skill).
4. `lean_verify` on each headline touched shows only the permitted axioms, and
   `lake comparator` and `lake env lean --run ../scripts/CheckExports.lean` pass (see the `build`
   skill).
5. The proof uses the hypotheses its source uses. If it closes from automation alone, or never
   uses a hypothesis, run the `spec-review` checks before reporting it as done.

## Proof idioms in this repo

- **Translated-code contracts** (theorems about Aeneas-translated Rust, e.g. `MercVerified/Refinement/Proofs/StrongSignature_Proofs.lean`) go through `Aeneas.Std.WP`: `spec_bind`, `spec_imp_exists`, `loop.spec_decr_nat` with explicit `measure`/`inv`/`post`, and `unfold <def>` before stepping through a `do`-block. Look at an existing loop proof before writing a new one — the shape is fairly fixed.
- **`while`/`for` loops in `Id.run do` pseudocode** (`MercLib/Algorithms/`): prefer Hoare triples (`Std.Do`, `import Std.Tactic.Do`) and `mvcgen` where the loop has a real invariant. The pattern (see `MercLib/Algorithms/Graph/Proofs/TarjanRunStep_Proofs.lean`, `MercLib/Algorithms/ParityGame/Proofs/Incomplete_Aux.lean`):
  ```
  open Std.Do in
  theorem foo_spec ... := by
    generalize h : foo x = r
    apply Id.of_wp_run_eq h
    mvcgen invariants
    | inv1 => fun s => ⟨measure s⟩                  -- termination variant of a `while`
    | inv2 => ⇓ x => match x with                    -- loop invariant, per exit kind
        | .inl s => ⌜Inv s⌝
        | .inr s => ⌜Inv s ∧ Done s⌝
    case vc1.step.isTrue => ...                      -- one case per verification condition
  ```
  Close the generated verification conditions with `grind`/`simp_all`/`omega` first. Put `mvcgen` proofs in a private `_Aux` module (or keep the lemmas `private`) so the lemmas it generates are not exported. `whileInduction` / `forInList_induction` from `MercLib/Util/Proofs/While_Proofs.lean` remain available for simple loops or when `mvcgen` produces unwieldy goals.
- **Pure theory** (`MercLib/Theory/*/Proofs/*.lean`) is mostly `rcases`/`obtain` destructuring, `calc` chains through `↔`/`⊆`, and targeted `simp [...]`/`rw [...]`. See lean-conventions for the general tactic-preference order (`grind`/`simp`/`omega`/`aesop`/`decide` before manual term-mode); `grind` is usually the best first attempt.
- No `native_decide` anywhere a headline depends on: the comparator cannot load its auxiliary axiom (see the `ci` skill).

## Fixing a failing proof

1. `lean_goal` at the failing line (omit `column` to see the state before and after the line).
2. `lean_multi_attempt` to test candidates without editing the file.
3. If automation stalls, the missing ingredient is usually an unfolding or a side condition, not a cleverer tactic: supply the equation (`unfold`, `simp [f]`) or the invariant as a hypothesis and retry.
4. If a supporting lemma might already exist, check `lean_local_search` (this project) before `lean_leansearch`/`lean_loogle`/`lean_hammer_premise` (cslib/Mathlib).
5. If you suspect the goal is false, test a concrete instance with `lean_run_code` before spending more effort.
   For a headline you cannot prove, try to disprove it the same way before you plan a longer
   proof.
6. If the general goal resists, prove a toy case first (a fixed small size, a single action, the
   finite or deterministic case), then generalise the argument that worked. Keep the toy case as
   a helper only if the general proof uses it.
7. Apply the fix, then re-run `lean_diagnostic_messages` on the file.

When a headline stays unproved, classify why before changing anything: the statement is too
strong or lacks a hypothesis the source has (a spec question, for the user); the statement and
the source mean different things (a mismatch, for the user); or, for translated code, the Rust
violates a correct contract. In the last case, report a discrepancy: the counterexample (checked
with `lean_run_code` or a merc test), the violated clause, and a suggested fix in merc. Never
bend the statement around the bug.

**File editing policy:** `MercLib/**/Proofs/` and `MercVerified/{Refinement,Lts}/Proofs/` files are machine-generated and can be freely modified. All other `MercLib/`, `MercVerified/Refinement/` and `MercVerified/Lts/` files, `Challenges/`, the comparator configs and `EXPORTS.md` are human-vetted — make only minimal, necessary changes (e.g. adding a spec `def` or a single helper `def`); do not refactor, reorder, or rewrite existing content. See the lean-conventions skill for the spec/Proofs/challenge split these files follow.

## Rules

- Never close a goal with `sorry` to make diagnostics pass. If a proof cannot be completed, say so and leave the goal open with an explanation.
- When an existing proof is replaced by `sorry` (e.g. a spec change breaks it, or it needs to be reworked later), keep the old proof body as a comment directly above the `sorry` rather than deleting it — it's a hint for whoever reproves it.
- Do not weaken, restate, or add a hypothesis to a headline theorem's signature to make it provable without saying so explicitly — that's a contract change, not a proof detail (see lean-conventions' spec/Proofs/challenge split). If the proof genuinely needs more than the spec grants, the spec itself needs a deliberate, reviewed edit, not a quiet signature change in the Proofs file.
- Helper lemmas in `Proofs/` files are `private` (see lean-conventions, "Exports").
- For a result from the literature, follow the source proof. Look up its key in
  `docbuild/docs/references.bib`, read the proof in that paper, and mirror its lemma structure in the
  helper lemmas. If the source relies on a fact that neither the repository nor Mathlib/cslib has,
  state it as a helper with `sorry` and report it. Do not invent other machinery to get around it.
- If a headline closes far more easily than its source proof, or without using a hypothesis the
  source needs, say so in the report: it may be vacuous (see the `spec-review` skill).
- Only add an import when a lemma genuinely needs it; after changing imports, run `lean_build` once so the LSP picks up the new dependency.
- Report per-file: clean / errors (with line numbers) / sorries.

## Finding definitions

Search with `lean_local_search`, or in `EXPORTS.md`, which lists the public declarations by module. LTS theory builds on `Cslib.LTS` (`Cslib.Foundations.Semantics.LTS.Basic`). The contracts for translated code are in the spec files of `MercVerified/`, and the translated Rust types in `MercVerified/Code/` (generated).
