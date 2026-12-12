#!/usr/bin/env bash
# Run with lake env bash replay-kernel.sh after lake build.
set -euo pipefail
cd -- "$(dirname -- "$0")"
export LEAN_NUM_THREADS=1
ulimit -c 0
leanchecker --verbose C100aNative
for src in C100a/*.lean; do
    module="${src%.lean}"
    leanchecker --verbose "${module//\//.}"
done
echo "Kernel replay passed for every declaration-bearing project module."
