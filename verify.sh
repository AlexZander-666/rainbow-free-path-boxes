#!/bin/bash
set -euo pipefail
export LEAN_NUM_THREADS=1
cd "$(dirname "$0")/lean"
test ! -e .lake || { echo "Use a fresh checkout" >&2; exit 2; }
lean --version
lake --version
python3 -IB ../check.py
lake build Box85 Audit Contract
lake env lean -j1 -DwarningAsError=true Audit.lean
lake env lean -j1 -DwarningAsError=true Contract.lean
for module in Box85 Contract Audit; do
    lake env leanchecker --verbose "$module"
    echo "replay $module exit 0"
done
