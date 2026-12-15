"""Build and check the perfect-power theorem on Lean 4.37.0."""

import argparse
import os
from pathlib import Path
import subprocess

from fetch_abc import ROOT, prepare


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    options = parser.add_mutually_exclusive_group()
    options.add_argument("--archive", type=Path, help="Local copy of the pinned MIT .ndjson.zst file")
    options.add_argument("--core-only", action="store_true", help="Check the upper bound and reduction")
    args = parser.parse_args()
    os.environ.setdefault("LEAN_NUM_THREADS", "2")
    os.environ["MATHLIB_NO_CACHE_ON_UPDATE"] = "1"
    version = subprocess.check_output(["lean", "--version"], cwd=ROOT, text=True).strip()
    print(version, flush=True)
    if "version 4.37.0," not in version:
        raise SystemExit("Use the exact stable release in lean/lean-toolchain")
    if args.core_only:
        subprocess.run(["lake", "build", "PerfectPowerGaps.Bridge", "PerfectPowerGaps.Sequence",
                        "PerfectPowerGaps.Structure"], cwd=ROOT, check=True)
        return
    subprocess.run(["lake", "build", "readArchive"], cwd=ROOT, check=True)
    prepare(args.archive)
    subprocess.run(["lake", "build", "PerfectPowerGaps"], cwd=ROOT, check=True)


if __name__ == "__main__":
    main()
