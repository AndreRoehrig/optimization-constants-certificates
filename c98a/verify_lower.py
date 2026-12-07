"""Verify the rational lower witness using the pinned quadratic-kernel intervals."""
import argparse
from fractions import Fraction as F
from hashlib import sha256
import importlib.util
from math import gcd
import os
from pathlib import Path
from tempfile import TemporaryDirectory
from urllib.request import urlopen

from verify_ceiling import N, primitive

HERE = Path(__file__).resolve().parent
COMMIT = "53b516c93f73d6bdb3aa526f8ba5f0d11290e069"
BASE = f"https://raw.githubusercontent.com/dualverse-ai/no-three-in-line/{COMMIT}/lower-bound-1.53002/supplement/"
FILES = {
    "verify_pillar1_quad.py": "ff386981ae8cd12a93845bb4e5b95e3b4834a576d51cb05333425f9c9360c46a",
    "pillar1_quad_enclose.c": "0c9afff214d18e990815bf961b968b6e18da81314e4b09e8a3c71545f9368a89",
}
DENSITY_SHA256 = "4e0cf99e194d684df72f1d9a15528aaf3bd38bdc90c48ddcaf6b544820112f18"


def interval_checker(directory, local):
    for name, digest in FILES.items():
        if local is None:
            with urlopen(BASE+name, timeout=60) as response:
                data = response.read()
        else:
            data = (local/name).read_bytes()
        assert sha256(data).hexdigest() == digest, name
        (directory/name).write_bytes(data)
    # Keep the published interval arithmetic and change only the cover acceptance
    # threshold and the maximum number of boxes per starting tile.
    source = directory/"pillar1_quad_enclose.c"
    text = source.read_text()
    for old, new in (("upper <= 998000000", "upper <= 999999900"),
                     ("MAX_BOXES_PER_TILE = 25000 }", "MAX_BOXES_PER_TILE = 250000 }")):
        assert text.count(old) == 1
        text = text.replace(old, new)
    source.write_text(text)
    spec = importlib.util.spec_from_file_location("wavefront_replay",
                                                  directory/"verify_pillar1_quad.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def max_load(rho, denominator):
    flat = [v for row in rho for v in row]
    assert max(flat) < 7*denominator and rho == list(map(list, zip(*rho)))
    maximum = F(max(map(sum, rho)), N*denominator)
    for a in range(1, 4):
        for r in range(1, a+1):
            if gcd(a, r) != 1:
                continue
            for reflected in (0, 1):
                for intercept in range(-N*r+1, N*a):
                    weights = primitive(a, r, intercept, reflected)
                    value = sum(w*x for w, x in zip(weights, flat) if w)/(N*N*denominator)
                    maximum = max(maximum, value)
    # For height at least four use the projection onto the dominant coordinate.
    assert F(max(flat), 4*denominator) < maximum
    return maximum


def verify(local):
    source = HERE/"density.json"
    assert sha256(source.read_bytes()).hexdigest() == DENSITY_SHA256
    os.environ.setdefault("OMP_NUM_THREADS", "8")
    with TemporaryDirectory() as tmp:
        directory = Path(tmp)
        engine = interval_checker(directory, local)
        engine.check_constants()
        n, denominator, rho = engine.read_density(source)
        assert n == N
        mass = F(sum(map(sum, rho)), N*N*denominator)
        line = max_load(rho, denominator)
        assert line == F(19967, 10000) < 2
        assert mass == F(29568259, 19200000)
        exe = directory/"cover"
        engine.compile_enclosure(n, exe)
        ((ticks, nodes, leaves, depth),) = engine.evaluate(exe, denominator, rho)
    kernel = F(ticks, 10**9)
    assert (ticks, nodes, leaves, depth) == (999999894, 2254603, 1690590, 16)
    assert 0 <= kernel <= F(999999900, 10**9) < 1
    print(f"Density mass {mass}, maximum primitive load {line}.")
    print(f"Kernel <= {kernel} on {nodes} boxes ({leaves} leaves, depth {depth}).")
    print(f"C98a >= {mass} = {float(mass):.12f} under the lifting theorem.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable the exact comparisons.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--supplement", type=Path, help="local checkout of the pinned supplement")
    verify(parser.parse_args().supplement)
