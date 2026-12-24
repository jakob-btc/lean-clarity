#!/usr/bin/env bash
# Runs a command in the pinned Lean container: no network, no privileges, only this repository mounted.
# LEAN_DIR=hbtc runs it in that folder.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
image=lean-clarity:4.37.1
docker image inspect "$image" >/dev/null 2>&1 || docker build -t "$image" - < "$root/scripts/Dockerfile"
# Docker refuses to start with more CPUs than there are.
have=$(docker info --format "{{.NCPU}}"); cpus=$(awk -v a="${LEAN_CPUS:-6}" -v b="$have" 'BEGIN { print (a + 0 < b + 0) ? a : b }')
exec docker run --rm --network none --cap-drop ALL --security-opt no-new-privileges --user "$(id -u):$(id -g)" -e HOME=/tmp \
  --cpus "$cpus" --memory "${LEAN_MEMORY:-10g}" -v "$root:/work" -w "/work/${LEAN_DIR:-.}" "$image" "$@"
