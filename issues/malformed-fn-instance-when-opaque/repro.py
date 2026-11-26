#!/usr/bin/env python3
"""Check malformed-fn-instance-when-opaque.

Translates a function item whose body Aeneas cannot translate (so it becomes
an axiom) and that is passed through a generic `Fn` bound. The original bug
was a `call_once` *axiom* with a flattened, wrong signature. With Aeneas
69280e07e, `call_once` is a correct `def` that calls the axiom; the only
remaining error is the `call_mut` one from ../call_mut-missing-output-wrapper/.

Exits with 0 if the original symptom (an `axiom ...call_once`) reproduces and
with 1 if it does not.
"""

import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
sys.dont_write_bytecode = True
from aeneas_probe import PROBES, report, translate_source  # noqa: E402

probe = {p.name: p for p in PROBES}["p5_opaque_unit_fn_item"]
out = translate_source("opaque_fn_item", probe.source)

print(f"aeneas: {out.detail}")
print(f"lean:   {out.lean_error or 'ok'}")
report(
    re.search(r"^axiom\s+\S*call_once", out.generated, re.MULTILINE) is not None,
    out,
    "`call_once` for the opaque function is emitted as a malformed axiom",
)
