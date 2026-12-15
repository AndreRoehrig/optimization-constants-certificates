"""Prepare the pinned proof dependencies in lean/vendor. Python 3.10+, standard library."""

import argparse
import hashlib
from io import BytesIO
from pathlib import Path
import re
import tarfile
from tempfile import TemporaryDirectory
from urllib.request import urlopen

ROOT = Path(__file__).resolve().parents[1] / "lean"
BASE = "https://math.mit.edu/~drew/alpoge-anon-claude/source/"
HASHES = {
    "Arithmetic_part10of14.tar.gz": "2806b4b5ab3f7917e134ec6f0e3a9e38f3cd87bc96474a455afed7efe46a40bc",
    "Arithmetic_part11of14.tar.gz": "d2cef27a4339fd50c92153af5da89cd0a80a2a4b7ee61324eca3b7dd3fbc1d62",
}
PREFIX = "Arithmetic/project-11/src/"
TARGET = "Statements.AbcInequalityRationalsProved"
IMPORT = re.compile(r"^(?:public )?import (?:all )?((?:P|Q|Statements)\.\w+)", re.M)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archives", type=Path, help="Directory of pre-downloaded archives for offline use")
    args = parser.parse_args()
    source = {}
    for name, digest in HASHES.items():
        if args.archives:
            data = (args.archives / name).read_bytes()
        else:
            with urlopen(BASE + name, timeout=120) as response:
                data = response.read(30_000_000)
        if hashlib.sha256(data).hexdigest() != digest:
            raise SystemExit(f"SHA-256 mismatch for {name}")
        print(f"Verified {name}")
        with tarfile.open(fileobj=BytesIO(data), mode="r:gz") as tar:
            for entry in tar:
                if not entry.name.startswith(PREFIX):
                    continue
                key = entry.name[len(PREFIX):]
                if not re.fullmatch(r"(?:P|Q|Statements)/[A-Za-z0-9_]+\.lean", key):
                    continue
                if not entry.isfile() or key in source:
                    raise SystemExit(f"Unexpected archive member {key}")
                source[key] = tar.extractfile(entry).read()
    needed = {}
    pending = [TARGET]
    while pending:
        key = pending.pop().replace(".", "/") + ".lean"
        if key not in needed:
            needed[key] = source[key]
            pending.extend(IMPORT.findall(source[key].decode("utf-8")))
    lines = sum(len(contents.splitlines()) for contents in needed.values())
    if (len(needed), lines) != (2511, 324565):
        raise SystemExit(f"Unexpected dependency closure of {len(needed)} files and {lines} lines")
    dest = ROOT / "vendor"
    if dest.exists() or dest.is_symlink():
        if dest.is_symlink() or not dest.is_dir():
            raise SystemExit("Unexpected vendor directory")
        files = {str(p.relative_to(dest)) for p in dest.rglob("*") if p.is_file()}
        if files != set(needed) or any((dest / k).read_bytes() != v for k, v in needed.items()):
            raise SystemExit("The existing vendor tree differs. Please use a clean checkout.")
    else:
        with TemporaryDirectory(dir=ROOT) as temp:
            stage = Path(temp) / "vendor"
            for key, contents in needed.items():
                target = stage / key
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes(contents)
            stage.rename(dest)
    print(f"Verified {len(needed):,} upstream modules ({lines:,} lines) in lean/vendor")


if __name__ == "__main__":
    main()
