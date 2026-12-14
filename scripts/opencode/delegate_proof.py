#!/usr/bin/env python3
"""Delegate one `sorry` in a `Proofs/` file to an opencode instance, then check the result.

    scripts/opencode/delegate_proof.py [-m MODEL] [-t SECONDS] FILE DECL [HINT ...]

Runs the opencode agent `prover` on the declaration `DECL` of `FILE`, then checks what it did
without trusting its own report:

* the declaration is still there and the file has fewer `sorry`s than before;
* no added line contains `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, ...;
* only `sorry` lines were removed (anything else may be a changed statement);
* `lake build <module>` succeeds.

Verdict (last line of output, and the exit code):

    PROVED  (0)  all checks passed; the proof is in FILE
    REVIEW  (2)  it builds, but lines other than the `sorry` changed: read the diff
    FAILED  (1)  FILE was restored to its state before the run

Everything is logged under `lean/.lake/delegate/<time>-<decl>/` (the agent's transcript, the file
before and after, the diff, the build log). See the `delegate-proofs` skill.

The opencode setup is self-contained in this directory: `opencode.json` (the lean-lsp MCP server)
and `agents/prover.md`. The script points opencode at them with `OPENCODE_CONFIG` and
`OPENCODE_CONFIG_DIR`, and runs a private server (`--standalone`) so that the shared background
service, which does not see these variables, is not used. opencode runs in `lean/`, so that `lake`
and the lean-lsp MCP server find the Lean project; it finds the repository's skills in
`.agents/skills/` by searching up to the git root. The user's global Claude Code skills are
switched off. The opencode binary is `$MERC_OPENCODE`, else `opencode` on PATH, else
`~/.opencode/bin/opencode`.
"""

import argparse
import difflib
import os
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
LEAN = ROOT / "lean"  # the Lake package: `lake` runs here
WORK = LEAN / ".lake" / "delegate"

# Tokens a delegated proof may not introduce anywhere.
BANNED = re.compile(
    r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|reduceBool|ofReduceBool|all_goals)\b"
    r"|set_option\s+(?:debug\.|maxRecDepth\b)"
)
# Additional tokens banned in Aeneas proofs under `MercVerified/` (see the `aeneas-proofs` skill).
BANNED_MERCVERIFIED = re.compile(
    r"\b(omega|linarith|nlinarith|partial_fixpoint_induct)\b"
    r"|(?<!\w)congr\b"
    r"|step\*\s*<;>"
)
# What may precede `sorry` on a removed line without it being part of a statement.
PROOF_PREFIX = re.compile(r"^(\s|by\b|:=|·|\.|<;>|\||=>|exact\b|;|\(|\))*$")


def lock(f, blocking: bool) -> bool:
    """Take an exclusive lock on the open file `f`; without `blocking`, give up if it is held."""
    if os.name == "nt":
        import msvcrt
        while True:
            try:
                msvcrt.locking(f.fileno(), msvcrt.LK_NBLCK, 1)
                return True
            except OSError:
                if not blocking:
                    return False
                time.sleep(1)
    import fcntl
    try:
        fcntl.flock(f, fcntl.LOCK_EX | (0 if blocking else fcntl.LOCK_NB))
        return True
    except BlockingIOError:
        return False


def opencode_binary() -> str | None:
    if os.environ.get("MERC_OPENCODE"):
        return os.environ["MERC_OPENCODE"]
    found = shutil.which("opencode")
    if found:
        return found
    home = Path.home() / ".opencode" / "bin"
    for name in ("opencode.exe", "opencode"):
        if (home / name).is_file():
            return str(home / name)
    return None


def read(path: Path) -> str:
    # Bytes, not text mode: text mode would turn CRLF files into LF ones when a file is restored.
    return path.read_bytes().decode()


def write(path: Path, text: str) -> None:
    path.write_bytes(text.encode())


def sorry_count(text: str) -> int:
    return len(re.findall(r"\bsorry\b", text))


def has_decl(text: str, decl: str) -> bool:
    return re.search(r"\b(theorem|lemma|def|instance|example)\s+" + re.escape(decl) + r"(?![\w.'])", text) is not None


def suspicious_removals(before: list[str], after: list[str]) -> list[str]:
    """Removed lines that are not just a `sorry` proof placeholder."""
    removed, added = [], []
    for line in difflib.ndiff(before, after):
        if line.startswith("- "):
            removed.append(line[2:])
        elif line.startswith("+ "):
            added.append(line[2:])
    bad = []
    for line in removed:
        if not line.strip():
            continue
        if "sorry" not in line:
            bad.append(line)
            continue
        prefix = line.split("sorry", 1)[0].rstrip()
        if PROOF_PREFIX.match(prefix):
            continue
        # `theorem foo : P := by sorry` on one line: the part before `sorry` must survive.
        if not any(a.startswith(prefix) for a in added):
            bad.append(line)
    return bad


def main() -> int:
    sys.stdout.reconfigure(encoding="utf-8", errors="replace")  # the Windows console default is not UTF-8
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("file", help="Lean file under a Proofs/ directory, relative to the repository root (lean/...)")
    ap.add_argument("decl", help="name of the declaration whose `sorry` is to be proved")
    ap.add_argument("hint", nargs="*", help="optional hint for the prover (proof idea, lemmas to use)")
    ap.add_argument("-m", "--model", default=os.environ.get("MERC_PROVER_MODEL"),
                    help="opencode model, provider/model (default: $MERC_PROVER_MODEL, else opencode's default)")
    ap.add_argument("-t", "--timeout", type=int, default=int(os.environ.get("MERC_PROVER_TIMEOUT", "1200")),
                    help="seconds before the opencode run is killed (default 1200)")
    args = ap.parse_args()

    path = (ROOT / args.file).resolve()
    try:
        rel = path.relative_to(ROOT)
        lean_rel = path.relative_to(LEAN)
    except ValueError:
        sys.exit(f"error: {args.file} is not inside the Lean project {LEAN.relative_to(ROOT)}/")
    if "Proofs" not in rel.parts or path.suffix != ".lean" or not path.is_file():
        sys.exit(f"error: {rel} is not an existing .lean file under a Proofs/ directory")
    before = read(path)
    if not has_decl(before, args.decl):
        sys.exit(f"error: no declaration `{args.decl}` in {rel}")
    if sorry_count(before) == 0:
        sys.exit(f"error: {rel} contains no `sorry`")

    WORK.mkdir(parents=True, exist_ok=True)
    # One delegate per file: two instances editing the same file overwrite each other.
    file_lock = open(WORK / (rel.as_posix().replace("/", "__") + ".lock"), "w")
    if not lock(file_lock, blocking=False):
        sys.exit(f"error: another delegate is already working on {rel.as_posix()}")

    run = WORK / f"{time.strftime('%Y%m%d-%H%M%S')}-{re.sub(r'[^\w.]', '_', args.decl)}"
    run.mkdir()
    write(run / "before.lean", before)

    prompt = (
        f"Prove the declaration `{args.decl}` in `{lean_rel.as_posix()}`: replace its `sorry` with a proof. "
        "Change nothing else in the file except adding private helper lemmas directly above it."
    )
    if args.hint:
        prompt += "\n\nHint from the requester: " + " ".join(args.hint)
    opencode = opencode_binary()
    if opencode is None:
        sys.exit("error: opencode not found (set MERC_OPENCODE, or put `opencode` on PATH)")
    cmd = [opencode, "run", "--standalone", "--agent", "prover", "--auto", "--archived",
           "--title", f"prove {args.decl}"]
    if args.model:
        cmd += ["--model", args.model]
    cmd.append(prompt)

    print(f"delegating {args.decl} ({rel}) to opencode"
          f"{' model ' + args.model if args.model else ''}; log: {run.relative_to(ROOT)}/", flush=True)
    env = dict(os.environ,
               OPENCODE_CONFIG=str(HERE / "opencode.json"),
               OPENCODE_CONFIG_DIR=str(HERE),
               OPENCODE_DISABLE_CLAUDE_CODE_SKILLS="1")
    timed_out = False
    with open(run / "opencode.log", "w", encoding="utf-8") as log:
        try:
            subprocess.run(cmd, cwd=LEAN, env=env, stdout=log, stderr=subprocess.STDOUT, timeout=args.timeout)
        except subprocess.TimeoutExpired:
            timed_out = True
        except FileNotFoundError:
            sys.exit(f"error: cannot run {opencode}")

    after = read(path)
    write(run / "after.lean", after)
    diff = "".join(difflib.unified_diff(
        before.splitlines(keepends=True), after.splitlines(keepends=True),
        f"a/{rel.as_posix()}", f"b/{rel.as_posix()}"))
    (run / "proof.diff").write_text(diff, encoding="utf-8")

    transcript = (run / "opencode.log").read_text(encoding="utf-8", errors="replace")
    claims = re.findall(r"RESULT: (?:PROVED|FAILED).*", transcript)
    tail = transcript.strip().splitlines()[-12:]

    problems: list[str] = []   # FAILED
    review: list[str] = []     # REVIEW
    if timed_out:
        problems.append(f"opencode timed out after {args.timeout}s")
    if after == before:
        problems.append("the file was not changed")
    else:
        if not has_decl(after, args.decl):
            problems.append(f"declaration `{args.decl}` no longer exists")
        if sorry_count(after) >= sorry_count(before):
            problems.append(f"`sorry` count did not go down ({sorry_count(before)} -> {sorry_count(after)})")
        added = [l[1:] for l in diff.splitlines() if l.startswith("+") and not l.startswith("+++")]
        is_merc_verified = lean_rel.parts[:1] == ("MercVerified",)
        banned = [l.strip() for l in added if BANNED.search(l) or (is_merc_verified and BANNED_MERCVERIFIED.search(l))]
        if banned:
            problems.append("added lines use a banned construct: " + " | ".join(banned[:5]))
        removed = suspicious_removals(before.splitlines(), after.splitlines())
        if removed:
            review.append("lines other than the `sorry` were removed or rewritten:\n"
                          + "\n".join("      - " + l.strip() for l in removed[:10]))

    if not problems:
        module = ".".join(lean_rel.with_suffix("").parts)
        # Serialise builds: concurrent `lake build`s write the same .olean files.
        with open(WORK / "build.lock", "w") as build_lock:
            lock(build_lock, blocking=True)
            build = subprocess.run(["lake", "build", module], cwd=LEAN, capture_output=True,
                                   text=True, encoding="utf-8", errors="replace")
        (run / "build.log").write_text(build.stdout + build.stderr, encoding="utf-8")
        if build.returncode != 0:
            errors = [l for l in (build.stdout + build.stderr).splitlines() if "error" in l][:8]
            problems.append(f"`lake build {module}` failed:\n" + "\n".join("      " + l for l in errors))

    print()
    if claims:
        print("agent said:", claims[-1])
    if problems:
        write(path, before)  # keep the tree compiling; the attempt is in after.lean
        print("agent's last lines:")
        print("\n".join("    " + l for l in tail))
        for p in problems:
            print("  ✗", p)
        print(f"{rel.as_posix()} restored; the attempt is in {run.relative_to(ROOT)}/after.lean")
        print("FAILED")
        return 1
    print(diff)
    if review:
        for r in review:
            print("  ?", r)
        print("It builds, but check in the diff above that no statement was changed.")
        print("REVIEW")
        return 2
    remaining = sorry_count(after)
    print(f"builds; {remaining} `sorry` left in {rel.as_posix()}")
    print("PROVED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
