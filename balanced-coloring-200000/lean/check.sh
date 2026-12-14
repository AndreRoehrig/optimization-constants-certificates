#!/usr/bin/env bash
# Run with lake env bash check.sh after lake build Bound.
# Each invocation replays just one module against its imports.
set -euo pipefail
for file in Cutoff298/*.lean New617/*.lean Bound.lean; do
    name=${file%.lean}
    leanchecker --verbose "${name//\//.}"
done
