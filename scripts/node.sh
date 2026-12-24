#!/usr/bin/env bash
# Runs the VM harness offline with the official VM, as installed by `npm ci --ignore-scripts --prefix harness`. SDK_MODULES can point at another
# node_modules folder with @stacks/clarinet-sdk; 4.3.0 or later is needed for epoch 4.1, the one mainnet runs.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
SDK_MODULES="${SDK_MODULES:-$root/harness/node_modules}"
[ -d "$SDK_MODULES/@stacks/clarinet-sdk" ] || { echo "run npm ci --ignore-scripts --prefix harness first, or set SDK_MODULES" >&2; exit 1; }
# Docker refuses to start with more CPUs than there are.
cpus=${JOBS:-4}; have=$(docker info --format "{{.NCPU}}"); [ "$cpus" -le "$have" ] || cpus=$have
exec docker run --rm --network none --cap-drop ALL --security-opt no-new-privileges --user "$(id -u):$(id -g)" --cpus "$cpus" --memory "$((cpus < 4 ? 4 : cpus))g" \
  -v "$root:/work" -v "$SDK_MODULES:/work/node_modules:ro" -w /work -e HOME=/tmp -e EPOCH \
  "${NODE_IMAGE:-node:24.22.3-bookworm@sha256:49f7adaf9f1574bc45c20ea317139b39a59d7e758d0e93745e112fd85cb42623}" "$@"
