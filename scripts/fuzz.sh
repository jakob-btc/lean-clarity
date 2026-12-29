#!/usr/bin/env bash
# Random contracts: makes them, runs them on the official VM, and replays them in Lean. A seed always gives the same ones.
# usage: fuzz.sh [first seed] [seeds] [programs for each]
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/record.sh
first=${1:-1}; seeds=${2:-8}; programs=${3:-25}
record harness/out/fuzz < <(for i in $(seq "$first" $((first + seeds - 1))); do echo "$i harness/fuzz.mjs $i $programs"; done)
grep -hE '^(seed|calls:|  (refused|unknown))' harness/out/fuzz/*.log
replay harness/out/fuzz/*.json
scripts/explore.sh harness/out/fuzz/*.json
scripts/post-conditions.sh harness/out/fuzz/*.json
