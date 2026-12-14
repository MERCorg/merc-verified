---
name: lean-conventions
description: Lean 4 coding and proof conventions used in this repository. Use when writing or editing `.lean` files, proofs, tactics, or structures in `MercLib/` or `MercVerified/`.
---

## Lean 4 Conventions

- Toolchain: (see `lean-toolchain`).
- `camelCase` for definitions and theorems; `PascalCase` for types and structures.
- Use `theorem` for propositions, `def` for computations. Prefer `structure` over nested `Sigma` types.
- Import from `Cslib` (e.g. `Cslib.Foundations.Semantics.LTS.Basic`) rather than reimplementing standard LTS theory.
- Every file is a Lean `module` (`module` header, `public import`, `@[expose] public section`), in `MercLib` and in `MercVerified` alike.
- Cite literature by adding an entry to `docbuild/docs/references.bib` (key `AuthorYear`, e.g. `Friedmann2009`) and linking it from the doc comment as a Markdown reference link, e.g. `[O. Friedmann and M. Lange, *Solving Parity Games in Practice*][Friedmann2009]` (Mathlib/doc-gen4 convention).
- Prefer automatic tactics (`grind`, `simp`, `omega`, `aesop`, `decide`) over manual term-mode proofs in `MercLib/`. `grind` is generally the most useful of these: try it first, not only for arithmetic/logical goals but also for case splits, congruence and goals that need a few hypotheses chained together (`grind [f, lemma]` to unfold or add facts). Fall back to `simp [...]` with targeted lemmas when `grind` is too slow or fails.
- **In `MercVerified/` (Aeneas-translated code), follow the `aeneas-proofs` skill instead of `omega`/`congr`:** prefer `agrind` > `grind` > `scalar_tac`, use `fcongr` (never bare `congr`), and never use `omega`, `linarith`, or `nlinarith` (they have no knowledge of Aeneas scalars, slices, or vectors).
- **Universal proof hygiene & incrementality** (applies to both `MercLib/` and `MercVerified/`):
  - **Address ALL warnings** — the only acceptable warning is `"declaration uses 'sorry'"` (and even `sorry`'d proofs must have zero other warnings: no unused `simp` args, dead tactics, unused variables, too many ids, or unnecessary `<;>`).
  - **Never use `all_goals`** (breaks incrementality by merging goals into one elaboration unit); use focused `·` (cdot) blocks, one per goal.
  - **Never put `set_option ... in` inside a `by` proof block** (only before a `theorem` declaration). **Never raise `maxRecDepth`** — diagnose the simp loop instead. Keep `maxHeartbeats` < 8M (restructure/decompose rather than bumping it).
  - **Keep proofs fast and reactive:** target < 60s wall-clock per proof and per file (including kernel checking), and < 0.5s incremental edits. Extract multi-line or 3+ inline `(by ...)` arguments of `exact`/`apply`/`refine` into `have` checkpoints; never embed expensive `(by cases ... <;> simp_all ...)` in theorem type signatures.
  - **Avoid `simp_all` in large contexts** (slow and drops hypotheses); prefer `grind` / `agrind` or `simp [*]` / `simp [h1, h2]`.
  - **Never write `def foo := sorry`** (even when scaffolding). Keep `sorry`'d proofs as plain `sorry` with a comment sketch (never expensive tactics before `sorry`).
  - **Comments:** never place a `/-- ... -/` doc comment directly before `set_option ... in` (parse error; use `/- ... -/`); put spaces around binary operators in comments (`j < N`, not `j<N`).
- Write algorithms (`MercLib/Algorithms/`) in `do` notation (`Id.run do` with `let mut`, `for`, `while`, early `return`), so that they read like the pseudocode they transcribe; prefer it over explicit recursion or folds unless the algorithm is naturally recursive.
- Where it is sensible (loops with an invariant, several mutable variables, early returns), prove properties of such `do` code with Hoare triples from `Std.Do` (`import Std.Tactic.Do`) and `mvcgen`, rather than unfolding the loop by hand. See the `prove` skill for the tactic pattern. For a short straight-line function, unfolding and `simp`/`grind` is simpler.
- **External models (`MercVerified/Code/*External*.lean`):** every external type and function from `TypesExternal_Template.lean` / `FunsExternal_Template.lean` is defined as a Lean model (never an `axiom`, never `partial`), citing its Rust source and leaving unspecified Rust behaviour unspecified (`Classical.choose` / `Classical.choice`). Mark model function `def`s `@[irreducible]` after their spec theorems, prove specs in `FunsExternal.lean` / `FunsExternalSpecs.lean`, and ensure downstream `Proofs/` files go strictly through the spec theorems. Enforced by `lake env lean --run ../scripts/CheckExternal.lean` (from `lean/`).

## Spec / Proofs / challenge split

For a contract theorem (an externally-meaningful claim about translated code, especially one still `sorry`), split it across three roles so a human only ever has to review the *statement*, never the proof:

1. **Spec** — in the human-vetted file of the area, state the claim as a named `def ... : Prop`, not a bare theorem. Naming it (rather than restating the same existential twice) is what prevents the spec and the proof from silently drifting apart. All of the theorem's hypotheses become parameters of the `def`; nothing here is proved.
2. **Proof** — in the matching `Proofs/` file (machine-generated, freely edited or regenerated), prove a `theorem` whose return type is exactly that spec `def` applied to the same parameters. Any private helper lemmas the proof needs live here too.
3. **Challenge** — in the human-vetted comparator challenge file under `Challenges/` (`Challenges/MercVerified.lean` for the `MercVerified` library, `Challenges/<Area>.lean` for `MercLib`), re-state the theorem with the *exact* same name and statement (binder names and kinds included) and proof `sorry`, and add its name to the matching comparator config (`comparator_MercVerified.json` or `comparator.json`). `lake comparator` checks that the solution module proves each challenged theorem with the same statement, using only the permitted axioms, so a regenerated proof that grows a hypothesis, narrows generality or gains an axiom is caught without a human diffing proofs. Keeping the statement out of the machine-generated `Proofs/` file means a regeneration can't silently drop or weaken it.

For a worked example, take a headline from a comparator config and `grep -rn <name> MercLib MercVerified Challenges`.

Only challenge the "headline" result(s) a file builds toward, not every intermediate/auxiliary lemma.

Before adding or changing a spec or challenge, check it with the `spec-review` skill. It covers
faithfulness to the source, degenerate cases, Mathlib junk values, non-vacuity and citations.

### Challenge documentation

Every theorem in a `Challenges/` file is the human-readable frontend of the library, so its doc comment says what it proves. Follow the Mathlib/CSLib docstring style (Mathlib's documentation guide; e.g. `Mathlib/Probability/CentralLimitTheorem.lean`, `Cslib/Foundations/Semantics/LTS/Bisimulation.lean`): a bold title for a named result, then the statement as plain prose, with continuation lines not indented. Do not use `* Given:` / `* Then:` bullet lists; neither library does.

```
/-- **Short title.** If <the hypotheses, including those hidden inside the spec `def`>, then
<the conclusion, in words>. <What is not covered, optional.> See `SpecDef` (`Area/File.lean`). -/
```

For example:

```
/-- **Branching bisimilarity is transitive.** In an LTS with a silent action, if
`s1 ≈br[lts] s2` and `s2 ≈br[lts] s3` then `s1 ≈br[lts] s3`. -/
```

Spell out every hypothesis that is not visible in the signature (those inside the spec `def`); hypotheses that are visible there may be summarised. A docstring may use more than one sentence or paragraph, but keep it as prose.

Module docstrings follow the Mathlib layout: `# Title`, an introduction (with references), then `## Main definitions`, `## Main statements`, `## Notation` and `## References` as needed, each item written as `` - `name`: one-line description ``.

### Exports

Proof modules export only their headline theorems:
* every other declaration in a `Proofs/` file is `private`, including proof-internal `structure`s, `inductive`s and `instance`s; sibling proof files that need it `import all` the module that declares it (with `import all`, field access, dot notation and anonymous constructors work on a `private structure` from another module);
* notations in proof files are `local`;
* a module holding headline theorems `public import`s only spec modules; other proof modules it builds on are imported privately (`import all`), so their remaining public declarations do not reach importers of the library (only modules reached through a chain of `public import`s are visible downstream);
* `permitted_axioms` in a comparator config lists only constants that are `axiom`s in both challenge and solution (an `opaque` is not an axiom and fails the comparator's kind check), and only ones that still exist (a stale entry crashes `leanexport`);
* a private name is invisible inside a public declaration and in `variable` binders of a public section; a private abbrev that shadows a global name (e.g. `ST`) then silently resolves to the global one, so write the full type there instead;
* what stays public (tagged *not a headline* in `EXPORTS.md`): a def used by generalized field notation on a value of a *public* type from another module (e.g. `e.d.PS` with `d : SigData`), and a structure named in a `variable` binder of a public section (e.g. `variable (e : Env …)`), together with what their public types mention;

`EXPORTS.md` (human-vetted) lists everything visible to an importer. `lake env lean --run ../scripts/CheckExports.lean` (from `lean/`) fails if the actual exports differ from it; `--write` regenerates it, and a human reviews the diff. A new export from a proof module therefore never goes in silently. Modules generated by Aeneas (`MercVerified/Code/` files with the Aeneas header) are listed only by declaration count; the regeneration check covers their contents.
