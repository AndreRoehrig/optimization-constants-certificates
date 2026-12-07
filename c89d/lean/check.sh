#!/bin/sh
set -eu
# Supply Pinho's pinned archive to replay with local inputs.
if [ "$#" -gt 1 ]; then
    echo "usage: check.sh [c6_ordered_type8.cert.xz]" >&2
    exit 2
fi
if [ "$#" -eq 1 ]; then
    archive=$(realpath "$1")
else
    scratch=$(mktemp -d)
    trap 'rm -f "$scratch/c6.cert.xz"; rmdir "$scratch"' EXIT
    archive="$scratch/c6.cert.xz"
    curl --fail --silent --show-error --location 'https://raw.githubusercontent.com/rpinho/math-certificates/603b40c6fee0f0c8a5b6cfa2b07f6f96545fb857/c89c/round3/certificates/c6_ordered_type8.cert.xz' --output "$archive"
fi
cd "$(dirname "$0")"
uv run --no-project --offline --no-cache --no-managed-python python -B prepare_inputs.py "$archive"
sha256sum -c inputs.sha256
if [ ! -d .lake/packages/mathlib/.lake/build/lib/lean/Mathlib ]; then
    lake exe cache get
fi
lake env lean --version
lake build
lake env lean Audit.lean
lake env lean Controls.lean
