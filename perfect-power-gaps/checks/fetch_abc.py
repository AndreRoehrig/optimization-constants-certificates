"""Fetch the pinned proof export and prepare its name indices. Standard library and zstd."""

import hashlib
import json
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory
from urllib.request import urlopen

CHECKS = Path(__file__).resolve().parent
ROOT = CHECKS.parent / "lean"
ARCHIVE = "https://math.mit.edu/~drew/alpoge-anon-claude/exports/project-11/AbcInequalityRationalsProved.solution.ndjson.zst"
COMPRESSED = "bb2e4ed71c50572e2ea02d0b06533f5767103ce78b1f33e972eb407874f9c4e1"
UNPACKED = "ff171433d3f76546656ddf368168fb4e3dfb924f64850b4b9a9d4ae53bb7b24d"
INTERFACE = "ddc01da8f9cfdc19f135acb8df6272c6575b3e1bddf8283839f1ba4f8a5d366f"


def verify(path, expected):
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(chunk)
    if digest.hexdigest() != expected:
        raise SystemExit(f"SHA-256 mismatch for {path.name}")
    print(f"{expected}  {path.name}", flush=True)


def index(src):
    """Distinguish declaration names from local binders and universe variables."""
    indices = set()
    with src.open("rb") as stream:
        for line in stream:
            if line.startswith((b'{"def":', b'{"thm":', b'{"axiom":', b'{"opaque":', b'{"quot":')):
                (decl,) = json.loads(line).values()
                indices.add(decl["name"])
            elif line.startswith(b'{"inductive":'):
                block = json.loads(line)["inductive"]
                for kind in ("types", "ctors", "recs"):
                    indices.update(item["name"] for item in block[kind])
    Path(str(src) + ".ids").write_text("\n".join(map(str, sorted(indices))) + "\n", encoding="ascii")


def prepare(archive=None):
    """Recheck the proof in the current kernel. Never download a compiled module."""
    build = ROOT / ".lake" / "build"
    target = build / "lib/lean/IntegerAbc.olean"
    target.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=build) as tmp:
        folder = Path(tmp)
        if archive is None:
            archive = folder / "abc.ndjson.zst"
            with urlopen(ARCHIVE, timeout=180) as response, archive.open("wb") as f:
                shutil.copyfileobj(response, f)
        verify(archive, COMPRESSED)
        proof, interface = folder / "abc.ndjson", folder / "interface.ndjson"
        with proof.open("wb") as stream:
            subprocess.run(["zstd", "-qdc", archive], stdout=stream, check=True)
        shutil.copyfile(CHECKS / "interface.ndjson", interface)
        for path, expected in [(proof, UNPACKED), (interface, INTERFACE)]:
            verify(path, expected)
            index(path)
        out = folder / target.name
        subprocess.run([build / "bin/readArchive", proof, interface, out], cwd=ROOT, check=True)
        out.replace(target)
