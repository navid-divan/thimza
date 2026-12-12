#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
PY=python3
if [ -x .venv/bin/python ]; then PY=.venv/bin/python; fi
"$PY" -m unittest discover -s tests
for name in honest bad_opening bad_response withheld_opening split_view replay; do
  "$PY" -m thimza scenario --level 1 --t 5 --name "$name"
done
"$PY" -m thimza network --level 1 --t 4 --latency-ms 1 --bandwidth-mbps 1000
echo "All tests and scenarios completed."
