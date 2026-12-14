---
name: delegate-proofs
description: How to split proving work across Claude subagents (`lean-prover`) and opencode instances (`scripts/opencode/delegate_proof.py`, agent `prover`). Use when there are several `sorry`s to close, when a proof breaks into independent helper lemmas, or when the user asks to delegate or parallelise proofs.
---

## The two kinds of workers

| Worker | What it is | Use it for |
|---|---|---|
| `lean-prover` | Subagent (`.agents/agents/lean-prover.md`), lean-lsp MCP, may delegate further | Proofs that need a plan: invariants, inductions over `while`/`for` loops, Aeneas `WP` loop specs, anything spanning several helper lemmas |
| opencode `prover` | `python scripts/opencode/delegate_proof.py lean/FILE DECL [HINT]` (from the repository root) runs `opencode run --agent prover` (`scripts/opencode/agents/prover.md`) | One routine lemma: list/`Nat` arithmetic, unfold-and-`simp`, case splits, goals `grind`/`aesop` nearly close |

If your harness has not registered `lean-prover`, give a general-purpose subagent the definition
file as its instructions.

The opencode setup lives entirely in `scripts/opencode/`: `opencode.json` configures the lean-lsp
MCP server, `agents/prover.md` defines the agent. The script points opencode at that directory
(`OPENCODE_CONFIG`, `OPENCODE_CONFIG_DIR`) and runs a private server (`--standalone`), because the
shared background service would not see those variables. It runs opencode in `lean/`, so that
`lake` and the lean-lsp MCP server find the Lean project; the agent finds the repository's skills
in `.agents/skills/` by searching up to the git root. The user's global Claude Code skills are switched off. The binary is
`$MERC_OPENCODE`, else `opencode` on PATH, else `~/.opencode/bin/opencode`. The lean-lsp MCP needs
`uvx` on PATH.

The opencode agent can only edit files under `Proofs/` and may only run `lake build`,
`lake env lean`, `grep`/`rg` and read-only `git`. The script does not trust its report. It checks
that the declaration still exists, that the number of `sorry`s went down, that no added line uses
`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by` or `set_option debug.*`,
that only `sorry` lines were removed, and that `lake build <module>` succeeds. The last line of
its output, and its exit code, is the verdict:

- `PROVED` (0): all checks passed; the proof is in the file.
- `REVIEW` (2): it builds, but lines other than a `sorry` were removed or rewritten. Read the
  printed diff: a changed statement is a contract change and must be reverted.
- `FAILED` (1): the file is restored. The agent's explanation (remaining goal, suspected missing
  hypothesis, counterexample) is printed and kept in the log.

Every run is logged under `lean/.lake/delegate/<time>-<decl>/` (`opencode.log`, `before.lean`,
`after.lean`, `proof.diff`, `build.log`).

Options: `-m provider/model` (or `MERC_PROVER_MODEL`) picks the opencode model; without it
opencode uses its own default. Check `opencode models` for what is available. `-t SECONDS` (or
`MERC_PROVER_TIMEOUT`, default 1200) bounds a run.

## Workflow

0. **Statements first.** Delegate the proof of a headline only once its statement has been
   reviewed (the `spec-review` skill, then a human). Workers prove statements; they never choose
   or repair them.
1. **Resource budget & isolation (before launching workers).**
   - Each Lean LSP server uses ~8 GB RAM: keep `max parallel heavy Lean agents ≤ RAM_GB / 8`
     (read-only research/review agents are lightweight and do not count against this limit).
   - Never give two agents the same file, and never edit an upstream dependency file while a
     downstream worker is running (check transitive imports first). Do shared cleanup (moving
     helpers, fixing upstream specs, deduplicating lemmas) in a **cleaning pass between waves
     only**, after every worker in the wave has finished.
   - **Never run destructive git commands** (`git checkout`, `git restore`, `git stash`,
     `git reset`) in multi-agent sessions: they silently wipe sibling workers' uncommitted edits.
   - Workers must **not** spawn heavy nested Lean subagents (other than single-lemma
     `delegate_proof.py` within the RAM budget).
2. **Inventory.** List the open goals: `grep -rn --include=*.lean '\bsorry\b' MercLib MercVerified`
   (the `sorry`s in `Challenges/` are intended). For each, note the file, enclosing declaration,
   and estimated difficulty (easy / medium / hard).
3. **Triage & sizing.** `lean_goal` on each `sorry` and one `lean_multi_attempt` with
   `["agrind", "grind", "simp_all", "scalar_tac", "aesop"]` (in `MercLib/`: `["grind", "simp_all",
   "omega", "aesop"]`). A goal that closes is done; just apply it. Size each worker unit by
   difficulty: **3–5 easy**, **1–2 medium**, or **1 hard** `sorry` per worker. Routine goals go to
   opencode; multi-lemma / invariant proofs go to `lean-prover`, grouped by file.
4. **Fan out (invoke skills first).**
   - Every worker prompt must start by telling the worker to read the relevant skills first
     (`prove`, `lean-conventions`, and `aeneas-proofs` for `MercVerified/`) and verify that
     `lean-lsp-mcp` tools are available before starting.
   - Opencode: one `scripts/opencode/delegate_proof.py` per lemma, run with `run_in_background`. Runs on
     *different* files may go in parallel (the script refuses a second run on the same file, and
     serialises the `lake build`s). Lemmas in the same file go one after another.
   - `lean-prover`: one Agent call per file or group of related files. Name the declarations, and
     give the plan if you have one. For a result from the literature, also name the source (its
     key in `docbuild/docs/references.bib` and the theorem number). Workers given the source proof
     follow it; workers without it tend to invent machinery. Do not give two agents the same file, and do not delegate to
     opencode a file a `lean-prover` agent is editing.
   - A large proof: first state its helper lemmas with `sorry` yourself and check that the main
     proof compiles from them, then hand the helpers out. The statements are where the thinking
     is; proving them is the part that parallelises. This skeleton is the blueprint: give each
     helper a doc comment naming the step of the source proof it is, and when the work spans
     sessions, record the plan (helpers, their sources, who proves what, what is open) in the
     workspace's `plans/` so that a fresh session can continue.
5. **Collect & review from scratch.**
   - For each `FAILED`, read the explanation. If it says the statement is false or lacks a
     hypothesis, fix the statement (it is your helper lemma, not a spec) or rethink the plan,
     rather than retrying the same thing. Retry with another model or a hint at most once; then
     give the lemma to `lean-prover` or prove it yourself.
   - When running a review pass on completed proofs, run every review **from scratch** (do not bias
     the reviewer with prior round findings; the reviewer must **read** the modified files, not
     just grep, and never trust comments). If a 3rd review round still finds issues, escalate to
     the user.
   - Between waves, triage new helpers into: (a) shared project helpers (move to a shared proof
     utility respecting the import DAG), (b) upstream Aeneas stdlib candidates (report to user),
     and (c) file-local `private` helpers.
6. **Check once at the end.** Run `lake build`, both comparator configs and the export check, as
   listed in the `build` skill, and the full audit in the `prove` skill's "Accepting a proof".
   Helpers added by workers are `private`, so `EXPORTS.md` should not change; if it does, a worker
   exported something by mistake.

## Rules

- Workers only ever edit `Proofs/` files. A change to a spec file, `Challenges/`, a comparator
  config or `EXPORTS.md` is the main session's decision and needs to be reported to the user.
- Keep the units small and checked. Long unsupervised runs drift: statements change, repairs in
  one place break another. Each delegated unit is one declaration or one file, and the checks run
  after each one, not only at the end.
- Report delegated results as what the checks established (`PROVED` after `lake build`), not what
  a worker said. A worker's `RESULT: PROVED` without the script's `PROVED` means nothing.
- No worker reviews its own output. Checks decide whether a proof holds; whether a statement is
  right is decided by the `spec-review` skill, run by an agent other than the one that wrote the
  statement, and then by a human.
- Bound each run by time (`-t`), not by proof size. A long proof that builds is fine; a run that
  does not finish is a sign that the plan is wrong.
- Leave `lean/.lake/delegate/` logs in place until the work is reported; they are not committed
  (`lean/.lake/` is ignored).
