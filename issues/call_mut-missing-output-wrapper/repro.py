#!/usr/bin/env python3
"""Reproduce call_mut-missing-output-wrapper: a closure or function returning
`()`, used through a generic `FnMut`/`Fn` bound, gets a `call_mut` of type
`Result Self` instead of `Result (Unit × Self)`.

Exits with 0 if the bug reproduces and with 1 if it does not.
"""

import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
sys.dont_write_bytecode = True
from aeneas_probe import PROBES, report, translate_source  # noqa: E402

probes = {p.name: p for p in PROBES}
closure = translate_source("unit_closure", probes["p5_unit_zero_capture"].source)
print(f"zero-capture closure: {closure.status} {closure.detail}")
fn_item = translate_source("unit_fn_item", probes["p5_unit_fn_item"].source)
print(f"function item:        {fn_item.status} {fn_item.detail}")

both = [closure, fn_item]
report(
    all(o.status == "lean-error" and "call_mut" in o.detail for o in both),
    fn_item,
    "both fail with 'Type mismatch ...call_mut'",
)
