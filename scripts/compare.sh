#!/usr/bin/env bash
# Records traces and syntax trees on the official VM, four jobs at a time, then checks them all in Lean.
# usage: compare.sh [seeds] [probe steps] [example steps]
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/record.sh
seeds=${1:-4}; probe=${2:-800}; examples=${3:-400}
record harness/out < <(
  echo "ast harness/ast.mjs harness/contracts.json"
  echo "refused harness/refused.mjs"
  for i in $(seq "$seeds"); do echo "probe-$i harness/probe.mjs $i $probe"; echo "examples-$i harness/examples.mjs $i $examples"
    echo "values-$i harness/values.mjs $i $probe"; echo "assets-$i harness/assets.mjs $i $probe"; echo "rules-$i harness/rules.mjs $i $examples"
    echo "chain-$i harness/chain.mjs $i $examples"; echo "keys-$i harness/keys.mjs $i $examples"; echo "traits-$i harness/traits.mjs $i 1"; echo "types-$i harness/types.mjs $i 3"; done)
replay --unreached harness/unreached.json --builtins harness/out/*.json
scripts/explore.sh harness/out/*-[0-9]*.json
scripts/post-conditions.sh harness/out/*-[0-9]*.json
scripts/prove.sh
