#!/usr/bin/env bash
# Optional. Recreate the 49 proof declarations in the archived Lean environment.
# Run from a full Git checkout. The normal verifier uses only Lean 4.37.0.
set -euo pipefail
source_dir=$(cd "$(dirname "$0")" && pwd)
repository=$(git -C "$source_dir" rev-parse --show-toplevel)
original=68325edfb66dd194c24def3ead466294dd788d74
exporter=076e8e57707e813375e8f9da8bf989799ace9680
output=$(mktemp -d)
echo "Building in $output"
export LEAN_NUM_THREADS=2
git -C "$repository" archive "$original:perfect-power-gaps" -- \
    lean/lakefile.toml lean/lake-manifest.json lean/lean-toolchain \
    checks/build.py checks/fetch_abc.py | tar -xf - -C "$output"
cd "$output"
uv run --no-project checks/fetch_abc.py
cd lean
lean --version | grep -F "version 4.34.1,"
lake exe cache get
lake env uv run --no-project python -B -c \
  'import sys; sys.path.insert(0, "../checks"); import build; build.build_abc(2)'
cp "$source_dir/IntegerAbc.lean" .
lake env bash -ec 'LEAN_PATH="$PWD/.lake/replay:$LEAN_PATH" lean -j1 -s65536 -o IntegerAbc.olean IntegerAbc.lean'
git clone https://github.com/leanprover/lean4export.git exporter
git -C exporter checkout --detach "$exporter"
cp lean-toolchain exporter/
cp "$source_dir/ExportInterface.lean" exporter/Main.lean
(cd exporter && lake build)
lake env bash -ec 'LEAN_PATH="$PWD:$PWD/.lake/replay:$LEAN_PATH" exporter/.lake/build/bin/lean4export' > interface.ndjson
cmp interface.ndjson "$source_dir/../interface.ndjson"
echo "Regenerated proof terms match byte for byte."
