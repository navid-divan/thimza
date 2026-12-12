#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
PY=python3
if [ -x .venv/bin/python ]; then PY=.venv/bin/python; fi
OUT="${1:-kat-generated}"
"$PY" -m thimza kat-gen --out "$OUT"
for name in Thimza-I Thimza-III Thimza-V; do
  cmp "$OUT/$name.kat" "kat/$name.kat"
done
"$PY" -m thimza kat-check --dir kat
echo "The generated test vectors equal the files in kat/, and every entry checks."
