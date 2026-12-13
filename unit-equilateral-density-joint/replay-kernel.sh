#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=1
ulimit -c 0
for src in C100aNative/*.lean JointNative/*.lean C100a/*.lean; do
    module="${src%.lean}"
    leanchecker --verbose "${module//\//.}"
done
echo "Kernel replay passed for all declaration-bearing modules. Two native_decide assumptions remain."
