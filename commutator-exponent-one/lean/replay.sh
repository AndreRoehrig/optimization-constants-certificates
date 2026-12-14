#!/usr/bin/env bash
# Run from this directory with lake env bash replay.sh after lake build C85.
set -euo pipefail
# The root only prints declarations. A bare C85 target would start all modules at once.
for file in C85/*.lean; do
    name=${file%.lean}
    echo "Replaying $name"
    leanchecker --verbose "${name//\//.}"
done
lean C85.lean
