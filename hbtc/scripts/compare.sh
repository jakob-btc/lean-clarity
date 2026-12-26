#!/usr/bin/env bash
# Records the hBTC contracts on the official VM, and checks that the model agrees.
# usage: compare.sh [seeds] [steps]
set -euo pipefail
cd "$(dirname "$0")/../.."
. scripts/record.sh
hbtc/scripts/fetch_contracts.py
seeds=${1:-4}; steps=${2:-150}
record hbtc/harness/out < <(
  echo "ast harness/ast.mjs hbtc/harness/contracts.json"
  for i in $(seq "$seeds"); do echo "hbtc-$i hbtc/harness/record.mjs $i $steps"; done)
replay --unreached hbtc/harness/unreached.json hbtc/harness/out/*.json
scripts/explore.sh hbtc/harness/out/hbtc-*.json
