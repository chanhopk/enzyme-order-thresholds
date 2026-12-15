#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 - <<'PY'
from pathlib import Path
import hashlib
for l in Path("SHA256SUMS").read_text().splitlines():
    h,f=l.split("  ",1)
    if hashlib.sha256(Path(f).read_bytes()).hexdigest()!=h:raise SystemExit("Mismatch: "+f)
print("Integrity verified")
PY
if [[ ${1:-} != --lean ]]; then exit 0; fi
cd lean
lake build CyclicDualPhos.Q8Threshold
lake env lean AuditAxioms.lean > replay-axioms.txt
python3 - <<'PY'
from pathlib import Path
import re
def parse(path):
    rows=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",Path(path).read_text())
    return {n:sorted(a.split(', ')) for n,a in rows}
expected={f"CyclicDualPhos.Q8.{s}":sorted(["propext","Classical.choice","Quot.sound"]) for s in ["protected_order","return_scale","orientation_threshold"]}
if parse('replay-axioms.txt')!=expected or parse('../audit/axioms.txt')!=expected:raise SystemExit("Axiom audit discrepancy")
print("All three declaration dependency sets match")
PY
