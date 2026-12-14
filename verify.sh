#!/usr/bin/env bash
set -euo pipefail
lean --version
lean -DwarningAsError=true Splice.lean
sha256sum --check SHA256SUMS
for check in checks/*.py; do python3 -B "$check"; done
