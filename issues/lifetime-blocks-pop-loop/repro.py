#!/usr/bin/env python3
"""Reproduce lifetime-blocks-pop-loop: translate `repro/` (which depends on
`typesdep/`) and check for "Could not match the contexts".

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
    out.status == "aeneas-error" and "Could not match the contexts" in out.detail,
    out,
    "Aeneas fails on `run` with 'Could not match the contexts'",
)
