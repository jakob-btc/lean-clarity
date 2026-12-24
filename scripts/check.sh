#!/usr/bin/env bash
# Builds the library, the examples and every proof, hBTC's included. A warning, such as a gap in a proof, is a failure.
set -euo pipefail
cd "$(dirname "$0")/.."
hbtc/scripts/fetch_contracts.py
scripts/lean.sh bash -c 'lake build --wfail && cd hbtc && lake build --wfail'
