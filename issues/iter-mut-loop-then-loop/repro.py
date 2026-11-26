#!/usr/bin/env python3
"""Reproduce iter-mut-loop-then-loop: translate `repro/` and check that the
generated Lean has a type error at the backward function of the `iter_mut`
loop.

Exits with 0 if the bug reproduces and with 1 if it does not.
"""

import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
sys.dont_write_bytecode = True
from aeneas_probe import translate_copy, report  # noqa: E402

out = translate_copy(HERE, "repro")
report(
    out.status == "lean-error" and "back" in out.detail,
    out,
    "Lean rejects the call to the `iter_mut` backward function ('Application type mismatch')",
)
