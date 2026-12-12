#!/usr/bin/env bash
# After the pinned mathlib cache is available, the entire proof is local.
set -euo pipefail
cd -- "$(dirname -- "$0")"
export LEAN_NUM_THREADS=2
sha256sum --check --quiet SHA256SUMS
lean --version
lake build
lake env lean -M4500 -j2 tests/Audit.lean
lake env bash replay-kernel.sh
