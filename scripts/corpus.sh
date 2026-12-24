#!/usr/bin/env bash
# Reads the real contracts on harness/corpus.json with the official parser and with ours, loads them, and counts what goes wrong.
# Download them first: node harness/corpus.mjs fetch
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/record.sh
out=harness/out/corpus; mkdir -p harness/out
scripts/node.sh node harness/corpus.mjs trees $out.trace > $out.log 2>&1 || { tail -5 $out.log; exit 1; }
tail -1 $out.log
replay $out.trace > $out.lean
node harness/corpus.mjs report $out.lean
