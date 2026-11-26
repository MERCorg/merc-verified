#!/usr/bin/env python3
"""Reproduce iterator-map-collect: translate `repro/` and check that the
generated Lean refers to an `Iterator.map` that the Lean library lacks.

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
    out.status == "lean-error" and "map" in out.detail,
    out,
    "the generated Lean uses `map`, which is not a field of the Lean `Iterator` structure",
)
