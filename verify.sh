#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONOPTIMIZE=0
lean --version | grep -F 'version 4.19.0'
if grep -nE '\b(sorry|admit|axiom|native_decide|unsafe|sorryAx)\b' -- *.lean; then
  echo 'Unexpected placeholder or trusted extension' >&2
  exit 1
fi
lake build
audit="$(mktemp)"
trap 'rm -f "$audit"' EXIT
lake env lean -DwarningAsError=true Audit.lean | tee "$audit"
python3 - "$audit" <<'PY'
import pathlib, re, sys
s = pathlib.Path(sys.argv[1]).read_text()
expected = set("splice codedTail lowerTail source transfer fixedSeedTransfer yes_iff formalTail mcsp exponential polynomial localTail rowBound cheapRows rowSound rowIndependent packed smallRows strongTail strongFinite uniformBound strongPolynomial strongExponential universalSource".split())
seen = {}
for name, deps in re.findall(r"'Adaptive\.(\w+)' depends on axioms: \[([^\]]*)\]", s):
    seen[name] = set(deps.split(', '))
if set(seen) != expected:
    raise SystemExit(f"Missing or unexpected axiom reports: {set(seen) ^ expected}")
for name, deps in seen.items():
    extra = deps - {'propext','Classical.choice','Quot.sound'}
    if extra:
        raise SystemExit(f"{name}: {extra}")
print(f"Axiom audit passed for {len(seen)} declarations.")
PY
sha256sum --check SHA256SUMS
for check in checks/*.py; do python3 -B "$check"; done
