#!/usr/bin/env python3
"""Run small Rust crates through Charon, Aeneas and Lean, and classify the result.

Used in two ways:

* As a library by the `issues/*/repro.py` scripts, through `translate` and
  `report`.
* As a script, to run the probe catalogue below. Each probe is a crate with a
  single function `run` that exercises one Rust pattern merc needs. The
  catalogue records the result expected with the pinned Aeneas, so after an
  Aeneas update this shows at a glance which limitations were fixed or newly
  introduced:

      python3 issues/aeneas_probe.py            # all probes
      python3 issues/aeneas_probe.py p4_skip    # selected probes
      python3 issues/aeneas_probe.py --list     # catalogue only

  The script exits with 1 if any probe's result differs from its expectation.

A result is one of:

* ``works``: Aeneas succeeds, the generated Lean typechecks, and it declares no
  axioms, so the function is a real ``def`` that can be reasoned about.
* ``axiom``: Aeneas and Lean succeed, but the generated file declares axioms
  (an unmodelled library function or type), so nothing can be proved about it.
* ``sorry``: the generated Lean typechecks only with ``sorry``.
* ``lean-error``: the generated Lean does not typecheck.
* ``aeneas-error``: Aeneas reports an ``[Error]`` (it then drops the body of the
  affected function) or crashes.
* ``charon-error``: Charon fails.

Needs ``3rd-party/aeneas`` built (``charon/bin/charon``, ``bin/aeneas``) and
``lake build`` run at the repository root, so ``lake env lean`` finds the
Aeneas library.
"""

from __future__ import annotations

import argparse
import re
import shutil
import subprocess
import sys
import tempfile
import textwrap
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
CHARON = REPO_ROOT / "3rd-party" / "aeneas" / "charon" / "bin" / "charon"
AENEAS = REPO_ROOT / "3rd-party" / "aeneas" / "bin" / "aeneas"

ANSI = re.compile(r"\x1b\[[0-9;?]*[A-Za-z]")


@dataclass
class Outcome:
    status: str
    detail: str = ""
    lean_file: Path | None = None
    log: str = ""
    # When Aeneas reports an error but still writes Lean code (it drops the
    # body of the affected function), the generated code is typechecked too,
    # and the Lean error, if any, is recorded here.
    lean_error: str = ""
    # The generated Lean code, if any.
    generated: str = ""


def _run(cmd: list[str], cwd: Path) -> tuple[int, str]:
    proc = subprocess.run(cmd, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, errors="replace")
    return proc.returncode, ANSI.sub("", proc.stdout)


def _first_line(log: str, pattern: str) -> str:
    """The line matching `pattern`, with the next line if it is a continuation."""
    lines = log.splitlines()
    for i, line in enumerate(lines):
        if re.search(pattern, line):
            out = line.strip()
            if i + 1 < len(lines) and lines[i + 1].startswith((" ", "Source:")) and not out.endswith("."):
                out += " " + lines[i + 1].strip()
            return out
    return ""


def translate(crate_dir: Path, workdir: Path | None = None) -> Outcome:
    """Translate the crate in `crate_dir` and typecheck the result.

    The crate is translated in place. Pass a copy (see `copy_tree`) to keep
    build output out of the repository.
    """
    crate_dir = crate_dir.resolve()
    workdir = (workdir or crate_dir).resolve()
    log = ""

    llbc = workdir / "crate.llbc"
    code, out = _run([str(CHARON), "cargo", "--preset=aeneas", "--dest-file", str(llbc)], crate_dir)
    log += out
    if code != 0 or not llbc.exists():
        return Outcome("charon-error", _first_line(out, r"error") or f"charon exited with {code}", log=log)

    dest = workdir / "lean"
    code, out = _run([str(AENEAS), "-backend=lean", f"-dest={dest}", str(llbc)], workdir)
    log += out
    aeneas_error = _first_line(out, r"\[Error\]|Uncaught exception|Fatal error|Internal error")
    if code != 0:
        aeneas_error = aeneas_error or f"aeneas exited with {code}"

    lean_files = sorted(dest.glob("*.lean"))
    if len(lean_files) != 1:
        return Outcome("aeneas-error", aeneas_error or f"expected one Lean file, got {len(lean_files)}", log=log)
    lean_file = lean_files[0]
    generated = lean_file.read_text()

    code, out = _run(["lake", "env", "lean", str(lean_file)], REPO_ROOT)
    log += out
    lean_error = ""
    if code != 0:
        lean_error = _first_line(out, r"error:")
        lean_error = lean_error.split("error:", 1)[1].strip() if lean_error else f"lean exited with {code}"

    if aeneas_error:
        return Outcome("aeneas-error", aeneas_error, lean_file, log, lean_error, generated)
    if lean_error:
        return Outcome("lean-error", lean_error, lean_file, log, lean_error, generated)
    if "declaration uses 'sorry'" in out:
        return Outcome("sorry", _first_line(out, r"sorry"), lean_file, log, generated=generated)

    axioms = re.findall(r"^axiom\s+(\S+)", generated, re.MULTILINE)
    if axioms:
        return Outcome("axiom", ", ".join(axioms), lean_file, log, generated=generated)
    return Outcome("works", "", lean_file, log, generated=generated)


def copy_tree(src: Path, dst: Path) -> Path:
    """Copy a directory of crates to `dst`, without build output."""
    shutil.copytree(src, dst, ignore=shutil.ignore_patterns("target", "*.llbc", "Cargo.lock", "out"))
    return dst


def translate_copy(src: Path, crate: str = "repro") -> Outcome:
    """Copy the directory `src` to a temporary directory and translate its crate `crate`."""
    with tempfile.TemporaryDirectory(prefix="aeneas-repro-") as tmp:
        root = copy_tree(src, Path(tmp) / "src")
        out = translate(root / crate)
        out.lean_file = None
        return out


def translate_source(name: str, source: str) -> Outcome:
    """Translate a one-file crate called `name` with the given `src/lib.rs`."""
    with tempfile.TemporaryDirectory(prefix="aeneas-repro-") as tmp:
        out = run_probe(P(name, "", "", source), Path(tmp))
        out.lean_file = None
        return out


def report(reproduced: bool, outcome: Outcome, expected: str) -> None:
    """Print the outcome of a `repro.py` script and exit.

    Exits with 0 if the bug still reproduces and with 1 if it no longer does.
    """
    print(f"result: {outcome.status}" + (f" ({outcome.detail})" if outcome.detail else ""))
    if reproduced:
        print(f"BUG REPRODUCED: {expected}")
        sys.exit(0)
    print(f"bug NOT reproduced (expected: {expected}); it may be fixed in this Aeneas version.")
    if outcome.log:
        print("\n--- log ---\n" + outcome.log[-4000:])
    sys.exit(1)


# ---------------------------------------------------------------------------
# Probe catalogue
# ---------------------------------------------------------------------------


@dataclass
class Probe:
    name: str
    expected: str
    blocker: str  # section of docs/aeneas-upstream-plan.md, or an issues/ folder
    source: str
    deps: dict[str, str] = field(default_factory=dict)


def P(name: str, expected: str, blocker: str, source: str) -> Probe:
    return Probe(name, expected, blocker, textwrap.dedent(source).strip() + "\n")


PROBES: list[Probe] = [
    # Blocker 1: closures that hold or take a `&mut`.
    P("p1_capture_mut_vec", "lean-error", "1", """
        pub fn apply<F: FnMut(usize) -> usize>(mut f: F, n: usize) -> usize { f(n) }
        pub fn run(v: &mut Vec<usize>) -> usize { apply(|i| { v.push(i); i + 1 }, 3) }
    """),
    P("p1_fnmut_mutref_arg", "lean-error", "1", """
        pub fn apply<F: FnMut(&mut u32)>(mut f: F, x: &mut u32) { f(x); }
        pub fn run(x: &mut u32) { apply(|y: &mut u32| *y += 1, x); }
    """),
    P("p1_iter_mut_fold", "lean-error", "1", """
        pub fn run(v: &mut [u32], out: &mut Vec<u32>) -> u32 {
            v.iter_mut().fold(0, |acc, x| { out.push(*x); *x += 1; acc + 1 })
        }
    """),
    # Blocker 2: `impl Iterator` returned from a trait method.
    P("p2_trait_impl_iter", "aeneas-error", "2", """
        pub trait T { fn items(&self) -> impl Iterator<Item = usize>; }
        pub struct S { pub v: Vec<usize> }
        impl T for S { fn items(&self) -> impl Iterator<Item = usize> { 0..self.v.len() } }
        pub fn run(s: &S) -> usize { let mut c = 0; for i in s.items() { c += i; } c }
    """),
    # Blocker 3: generic method bounded by its own trait.
    P("p3_self_bounded", "lean-error", "3", """
        pub trait L { type Label; fn n(&self) -> usize; fn merge<M: L<Label = Self::Label>>(self, other: &M) -> usize; }
        pub struct S;
        impl L for S { type Label = u32; fn n(&self) -> usize { 1 } fn merge<M: L<Label = u32>>(self, o: &M) -> usize { o.n() + 1 } }
        pub fn run(s: S, t: &S) -> usize { s.merge(t) }
    """),
    # Blocker 4: missing iterator models.
    P("p4_copied", "aeneas-error", "4", """
        pub fn run(v: &[u32]) -> u32 { let mut s = 0; for x in v.iter().copied() { s += x; } s }
    """),
    P("p4_cloned_chain_once", "aeneas-error", "4", """
        pub fn run(v: &[u32]) -> Vec<u32> { v.iter().cloned().chain(std::iter::once(7)).collect() }
    """),
    P("p4_chain", "axiom", "4", """
        pub fn run(a: &[u32], b: &[u32]) -> u32 { let mut s = 0; for x in a.iter().chain(b.iter()) { s += *x; } s }
    """),
    P("p4_skip", "axiom", "4", """
        pub fn run(v: &[u32]) -> u32 { let mut s = 0; for x in v.iter().skip(1) { s += *x; } s }
    """),
    P("p4_filter", "axiom", "4", """
        pub fn run(v: &[u32]) -> u32 { let mut s = 0; for x in v.iter().filter(|x| **x > 2) { s += *x; } s }
    """),
    P("p4_max_by_key", "axiom", "4", """
        pub fn run(v: &[u32]) -> Option<&u32> { v.iter().max_by_key(|x| **x) }
    """),
    P("p4_any_all", "axiom", "4", """
        pub fn run(v: &[u32]) -> bool { v.iter().any(|x| *x == 3) && v.iter().all(|x| *x < 10) }
    """),
    P("p4_extend", "axiom", "4", """
        pub fn run(v: &mut Vec<usize>, n: usize) { v.extend(0..n); }
    """),
    P("p4_sort_by_key", "axiom", "4", """
        pub fn run(v: &mut Vec<(u32, u32)>) { v.sort_unstable_by_key(|p| p.0); }
    """),
    P("p4_resize_with", "axiom", "4", """
        pub fn run(v: &mut Vec<u32>, n: usize) { v.resize_with(n, || 0); }
    """),
    # Blocker 5: unit-returning closure that captures nothing.
    P("p5_unit_zero_capture", "lean-error", "5", """
        pub fn apply<F: FnMut(usize)>(mut f: F, n: usize) { f(n) }
        pub fn run(n: usize) { apply(|_i| {}, n) }
    """),
    P("p5_unit_fn_item", "lean-error", "5", """
        pub fn log_progress(p: (usize, usize)) { let _ = p.0 + p.1; }
        pub fn apply<F: Fn((usize, usize))>(f: F, n: usize) { f((n, n)) }
        pub fn run(n: usize) { apply(log_progress, n) }
    """),
    P("p5_opaque_unit_fn_item", "aeneas-error", "malformed-fn-instance-when-opaque", """
        // `log_progress` fails to translate (blocker 7), so it becomes an axiom.
        pub fn log_progress(p: (usize, usize)) {
            let v = [p.0, p.1];
            for i in 0..2 { for j in 0..2 { if v[i] == j { return; } } }
        }
        pub fn apply<F: Fn((usize, usize))>(f: F, n: usize) { f((n, n)) }
        pub fn run(n: usize) { apply(log_progress, n) }
    """),
    # Blocker 6: function-pointer types.
    P("p6_phantom_fn", "aeneas-error", "6", """
        use std::marker::PhantomData;
        pub struct Tagged<T> { pub idx: usize, _m: PhantomData<fn() -> T> }
        pub fn run<T>(t: &Tagged<T>) -> usize { t.idx }
    """),
    # Blocker 7: `return` inside nested loops.
    P("p7_return_nested", "aeneas-error", "7", """
        pub fn run(v: &[Vec<u32>], k: u32) -> Option<usize> {
            for i in 0..v.len() { for j in 0..v[i].len() { if v[i][j] == k { return Some(i); } } }
            None
        }
    """),
    P("p7_seq_loops_two_returns", "aeneas-error", "nested-while-loops", """
        pub fn run(a: &[usize], b: &[usize], k: usize) -> Option<usize> {
            let mut t = 0;
            for i in 0..a.len() { t += a[i]; }
            for i in 0..b.len() { if b[i] == k { return Some(i + t); } }
            let mut j = 0;
            while j < a.len() { if a[j] == k { return Some(j); } j += 1; }
            None
        }
    """),
    # Blocker 8: `HashMap` lookup and insert in a loop.
    P("p8_hashmap_loop", "aeneas-error", "8", """
        use std::collections::HashMap;
        pub fn run(keys: &[u32]) -> Vec<usize> {
            let mut m: HashMap<u32, usize> = HashMap::new();
            let mut out = Vec::new();
            for k in keys {
                let id = match m.get(k) { Some(i) => *i, None => { let i = m.len(); m.insert(*k, i); i } };
                out.push(id);
            }
            out
        }
    """),
    # Iterator adapters with `collect`.
    P("p9_map_collect", "lean-error", "iterator-map-collect", """
        pub fn run(n: usize) -> Vec<usize> { (0..n).map(|i| i + 1).collect() }
    """),
    P("p9_slice_map_collect", "lean-error", "iterator-map-collect", """
        pub fn run(v: &[u32]) -> Vec<u32> { v.iter().map(|x| *x + 1).collect() }
    """),
    P("p9_extend_map", "lean-error", "iterator-map-collect", """
        pub fn run(v: &mut Vec<usize>, n: usize) { v.extend((0..n).map(|i| i * 2)); }
    """),
    P("p9_range_collect", "works", "-", """
        pub fn run(n: usize) -> Vec<usize> { (0..n).collect() }
    """),
    # `iter_mut` loops.
    P("p10_iter_mut_alone", "works", "-", """
        pub fn run(a: &mut Vec<usize>) { for x in a.iter_mut() { *x += 1; } }
    """),
    P("p10_iter_mut_with_state", "works", "-", """
        pub fn run(a: &mut Vec<usize>) -> usize { let mut c = 0; for x in a.iter_mut() { *x += 1; c += 1; } c }
    """),
    P("p10_iter_mut_then_loop", "lean-error", "iter-mut-loop-then-loop", """
        pub fn run(a: &mut Vec<usize>, b: &[usize]) -> usize {
            for x in a.iter_mut() { *x += 1; }
            let mut t = 0;
            for &x in b { t += x; }
            t
        }
    """),
    # Sequential loops.
    P("p11_four_seq_loops", "works", "nested-while-loops", """
        pub fn run(a: &mut Vec<usize>, b: &[usize]) -> usize {
            let mut t = 0;
            for i in 0..a.len() { a[i] += 1; }
            for i in 0..b.len() { t += b[i]; }
            let mut j = 0;
            while j < a.len() { if a[j] == t { break; } j += 1; }
            for i in 0..j { t += a[i]; }
            t
        }
    """),
    P("p11_loop_then_return_loop", "works", "nested-while-loops", """
        pub fn run(a: &[usize], b: &[usize], k: usize) -> Option<usize> {
            let mut t = 0;
            for i in 0..a.len() { t += a[i]; }
            for i in 0..b.len() { if b[i] == k { return Some(i + t); } }
            None
        }
    """),
    P("p11_return_loop_then_loop", "works", "nested-while-loops", """
        pub fn run(a: &[usize], b: &[usize], k: usize) -> Option<usize> {
            for i in 0..b.len() { if b[i] == k { return Some(i); } }
            let mut t = 0;
            for i in 0..a.len() { t += a[i]; }
            Some(t)
        }
    """),
    # Patterns that work, kept to catch regressions.
    P("ok_vec_from_elem", "works", "-", """
        pub fn run(n: usize) -> Vec<usize> { let mut v = vec![0usize; n]; if n > 0 { v[0] = 1; } v }
    """),
    P("ok_vec_swap_to_vec", "works", "-", """
        pub fn run(v: &mut Vec<u32>, n: usize) -> Vec<u32> { if n < v.len() && 0 < v.len() { v.swap(0, n); } if n <= v.len() { v[..n].to_vec() } else { vec![] } }
    """),
    P("ok_rev", "works", "-", """
        pub fn run(v: &[u32]) -> u32 { let mut s = 0; for i in (0..v.len()).rev() { s = s * 2 + v[i]; } s }
    """),
    P("ok_fn_item_as_fn", "works", "-", """
        fn inc(x: usize) -> usize { x + 1 }
        pub fn apply<F: Fn(usize) -> usize>(f: F, n: usize) -> usize { f(n) }
        pub fn run(n: usize) -> usize { apply(inc, n) }
    """),
]


def write_crate(probe: Probe, root: Path) -> Path:
    crate = root / probe.name
    (crate / "src").mkdir(parents=True)
    (crate / "src" / "lib.rs").write_text(probe.source)
    (crate / "Cargo.toml").write_text(textwrap.dedent(f"""\
        [package]
        name = "{probe.name}"
        edition = "2024"
        version = "0.1.0"

        [package.metadata.charon]
        include = ["{probe.name}"]
    """))
    return crate


def run_probe(probe: Probe, root: Path) -> Outcome:
    return translate(write_crate(probe, root))


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("names", nargs="*", help="probes to run (default: all)")
    parser.add_argument("-j", "--jobs", type=int, default=4, help="parallel probes (default: 4)")
    parser.add_argument("--keep", type=Path, help="keep the generated crates and output in this directory")
    parser.add_argument("--list", action="store_true", help="list the probes and exit")
    parser.add_argument("-v", "--verbose", action="store_true", help="print the log of every changed probe")
    args = parser.parse_args()

    probes = [p for p in PROBES if not args.names or p.name in args.names]
    unknown = set(args.names) - {p.name for p in PROBES}
    if unknown:
        parser.error(f"unknown probes: {', '.join(sorted(unknown))}")

    if args.list:
        for p in probes:
            print(f"{p.name:28} {p.expected:13} {p.blocker}")
        return 0

    for tool in (CHARON, AENEAS):
        if not tool.exists():
            print(f"missing {tool}; build 3rd-party/aeneas first", file=sys.stderr)
            return 2

    if args.keep:
        args.keep.mkdir(parents=True, exist_ok=True)
        root = args.keep
        cleanup = None
    else:
        cleanup = tempfile.TemporaryDirectory(prefix="aeneas-probe-")
        root = Path(cleanup.name)

    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        outcomes = list(pool.map(lambda p: run_probe(p, root), probes))

    changed = 0
    print(f"{'probe':28} {'blocker':34} {'expected':13} {'actual':13} detail")
    for probe, out in zip(probes, outcomes):
        mark = "" if out.status == probe.expected else "  <-- CHANGED"
        changed += bool(mark)
        detail = out.detail if len(out.detail) < 100 else out.detail[:97] + "..."
        print(f"{probe.name:28} {probe.blocker:34} {probe.expected:13} {out.status:13} {detail}{mark}")
        if mark and args.verbose:
            print(textwrap.indent(out.log[-3000:], "    | "))
    print(f"\n{len(probes)} probes, {changed} changed")

    if cleanup:
        cleanup.cleanup()
    return 1 if changed else 0


if __name__ == "__main__":
    sys.exit(main())
