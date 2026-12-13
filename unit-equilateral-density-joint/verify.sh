#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=2
sha256sum --check --quiet SHA256SUMS
lean --version
lake build
lake env lean -j2 tests/Audit.lean
lake env lean -j2 tests/Reject.lean
lake env bash replay-kernel.sh
