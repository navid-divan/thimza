#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
PY=python3
if [ -x .venv/bin/python ]; then PY=.venv/bin/python; fi
OUT="${OUT:-results}"
"$PY" -m thimza bench all --out "$OUT" "$@"
"$PY" -m thimza figures --results "$OUT" --out "$OUT/figures"
echo "Measurements are in $OUT and figures in $OUT/figures."
