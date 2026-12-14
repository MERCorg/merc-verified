---
name: spec-review
description: Checks that a human-vetted statement (a spec `def ... : Prop`, a `Challenges/` theorem, a definition it uses) says what the paper says, and is not vacuous. Use when writing or changing a spec or challenge, when a headline proof turned out suspiciously easy, or when the user asks to review statements.
---

## Why

The comparator and the kernel prove that a proof matches its challenge. They do not check that
the challenge states the intended theorem. A misformalised statement is the main way a fully
verified library can still be wrong. In 2026 AI-for-mathematics work, the recurring failures were
misstated problems, solving a variant instead, vacuous targets, and placeholder definitions that
type-check but "prove nothing real". Agents handle mechanical feedback well, but they are weak at
choosing definitions. That is why statements stay human-vetted.

## Checklist for a statement

Compare the statement with its source: the cited paper, found by its key in `docbuild/docs/references.bib` (read the theorem, not your
memory of it). Then check:

1. **Same theorem, neither stronger nor weaker.** Every hypothesis in the source appears, either
   as a parameter or inside the spec `def`, and no extra hypothesis is added. Quantifier order
   matches (`∀ ∃` versus `∃ ∀`), and so does the quantifier scope.
2. **Degenerate cases.** Empty LTS, zero states, empty action set, `n = 0`, an empty partition.
   Does the source exclude them, and does the Lean statement exclude the same ones?
3. **Junk values.** Mathlib totalises partial operations, and a statement can hold by accident
   through them: `Nat` subtraction truncates, `x / 0 = 0`, `tsum` of a non-summable function is
   `0`, `sSup`/`limsup` default to `0` or `⊥`, `List.head!`/`getD` defaults, `Classical.choose` on an
   unproved existential. Check that each one is guarded, or is irrelevant.
4. **Non-vacuity.** The hypotheses must be satisfiable together. Add a concrete instance that
   satisfies all of them as an `example` in `MercLibTest/`, so it stays checked; `lean_run_code`
   is for trying one out. Hypotheses that cannot hold together make the theorem trivially true.
5. **Each hypothesis is needed.** For each hypothesis that matters, find the standard
   counterexample from the source and check that the conclusion fails once the hypothesis is
   dropped. Keep that counterexample as a test in `MercLibTest/`. If nothing breaks, either the
   hypothesis is redundant or the conclusion is too weak.
6. **Definitions, not only theorems.** A new `def` used by a spec is part of the trusted
   statement. Use the source's names (see the lean-conventions skill). Prefer an existing
   Mathlib/cslib notion to a new one, and never accept a placeholder (`True`, a constant, an
   `opaque` with no meaning) where the source has real content.
7. **Citations.** A cited key exists in `docbuild/docs/references.bib`, and the theorem or section number in the docstring says what the docstring
   claims. Never cite from memory.
8. **Trusted base of translated code (External models and opaque lists).** A contract about Rust
   code holds only for the code that was translated. Functions in the `opaque` list of
   `verified/Cargo.toml`, and every external **model** in
   `MercVerified/Code/{TypesExternal,FunsExternal,FunsExternalSpecs}.lean` (there must be zero
   `axiom`s, enforced by `scripts/CheckExternal.lean`), are part of the trusted
   statement. List the ones the statement depends on and review each model line-by-line against its
   cited Rust source:
   - Does the model match the Rust code, including panic conditions (`fail .panic`)?
   - Does it avoid over-committing unspecified Rust behaviour (sort stability/tie-breaking, hash
     values, pool/pointer ordering must stay unspecified via `Classical.choose`/`Classical.choice`)?
   - Are model function definitions `@[irreducible]`, and do proofs never unfold them directly?
   - For public API specs: do preconditions cover all documented Rust API usages, and are
     postconditions direct functional equalities (no decomposed internal-state existentials)?
   A new opaque entry or external model weakens or changes what the theorem says about merc and is
   reviewed like a statement change, never added to make a proof go through.
9. **Never trust comments at face value.** Independently verify every claim a docstring or comment
   makes (invariant preservation, soundness rationale, cited paper theorem number, Rust file/line).
   Comments can be stale or wrong; only the Lean statement and source text count.

## Who reviews

Review a statement before anyone tries to prove it: a proof found for the wrong statement is
wasted, and it makes the wrong statement look settled. The reviewer is not the agent that drafted
the statement. When a question about the intended version cannot be settled from the source (an
ambiguous definition, two readings of a theorem), ask the user instead of choosing.

## Warning signs after proving

- A headline theorem closes from automation alone (`grind`, `simp_all`, `decide`), or its proof
  never uses a hypothesis that the source relies on. Re-run items 3–5 before you report it as done.
- A proof needed a spec change or an extra hypothesis to go through. That is a contract change:
  report it to the user, with the reason, and never fold it in silently.
- A proof that is much shorter than the paper's. That can happen, but check why.

## Reporting

Report per statement: the source location (paper and theorem number), the
checklist items that were checked and how, and any doubt. A statement is "reviewed" only after a
human has read that report and accepted it, not on an agent's own verdict.
