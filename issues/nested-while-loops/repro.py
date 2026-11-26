#!/usr/bin/env python3
"""Check nested-while-loops.

The original bug, sequential loops being extracted as nested loops, is fixed
in Aeneas 69280e07e. This script checks that four sequential loops translate,
and reproduces the remaining variant: three sequential loops where two contain
a `return` fail with "Breaks to outer loops are not supported yet".

Exits with 0 if the remaining variant reproduces and with 1 if it does not
(or if the original bug is back, which is reported separately).
"""

import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
sys.dont_write_bytecode = True
from aeneas_probe import PROBES, report, translate_source  # noqa: E402

probes = {p.name: p for p in PROBES}

fixed = translate_source("seq_loops", probes["p11_four_seq_loops"].source)
print(f"four sequential loops: {fixed.status} {fixed.detail}")
if fixed.status != "works":
    print("REGRESSION: four sequential loops no longer translate")
    sys.exit(1)

out = translate_source("seq_loops_two_returns", probes["p7_seq_loops_two_returns"].source)
report(
    out.status == "aeneas-error" and "Breaks to outer loops" in out.detail,
    out,
    "three sequential loops, two with a `return`, fail with 'Breaks to outer loops are not supported yet'",
)
