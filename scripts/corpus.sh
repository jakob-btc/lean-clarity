#!/usr/bin/env bash
# Reads the real contracts on harness/corpus.json with the official parser and with ours, loads them, and counts what goes wrong.
# Then makes random calls to them on the VM and in the model. It fails if a result differs.
# Download them first: node harness/corpus.mjs fetch
# usage: corpus.sh [seed]          JOBS=12 records twelve parts at a time
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/record.sh
seed=${1:-1}; out=harness/out/corpus; real=harness/out/real; parts=96
mkdir -p harness/out "$real"; rm -f "$real"/*.txt
scripts/node.sh node harness/corpus.mjs trees $out.trace > $out.log 2>&1 || { tail -5 $out.log; exit 1; }
tail -1 $out.log
replay $out.trace > $out.lean
node harness/corpus.mjs report $out.lean
# `calls` at the end judges what the replays print
record "$real" < <(for i in $(seq 0 $((parts - 1))); do echo "$i harness/real.mjs $seed $i $parts"; done)
scripts/lean.sh bash -c 'ls "$1"/*.json | xargs -P 6 -I{} sh -c ".lake/build/bin/replay {} > {}.txt 2>&1 || true"' _ "$real"
node harness/corpus.mjs calls "$real"
