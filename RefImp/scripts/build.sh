#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
PYTHON="${PYTHON:-python3}"
if [ "${1:-}" = "--pinned" ]; then
  REQUIREMENTS=(-r requirements-lock.txt)
else
  REQUIREMENTS=(-r requirements.txt "matplotlib>=3.5")
fi
"$PYTHON" -m venv .venv
.venv/bin/python -m pip install --upgrade pip
.venv/bin/python -m pip install "${REQUIREMENTS[@]}"
.venv/bin/python -m compileall -q thimza tests
.venv/bin/python -m thimza demo --level 1 --n 3 --t 2 > /dev/null
echo "Build complete. The environment is in .venv, and the scripts in scripts/ use it."
