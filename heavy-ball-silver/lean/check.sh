#!/usr/bin/env bash
# Run with lake env bash check.sh after lake build C35b.
set -euo pipefail
for file in C35b/*.lean; do
    name=${file%.lean}
    echo "Replaying $name"
    leanchecker --verbose "${name//\//.}"
done
# The root contains only the import and print commands.
lean C35b.lean
