"""Check a covering inequality for every 24-by-24 quadratic-clock density."""
from fractions import Fraction as F
import json
from math import gcd, isqrt
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
N = 24
TICKS = 2**18
SLICES = 7680
TEST_SCALE = 1000
WEIGHT_SCALE = 10**9


def norm_bound(tests):
    # Machin's identity and the alternating arctangent series give pi < 355/113.
    def atan(q, terms):
        return sum(F((-1)**i, (2*i+1)*q**(2*i+1)) for i in range(terms))
    pi_upper = F(355, 113)
    assert 16*atan(5, 7) - 4*atan(239, 4) < pi_upper
    sq = pi_upper**2 * 2*sum(v*v for chart in tests for v in chart)
    sq /= 3*len(tests[0])*TEST_SCALE**2
    precision = 10**12
    return F(1+isqrt((sq*precision**2).__floor__()), precision)


def lengths(executable, entries, bins):
    rows = [f"{len(entries)} {bins}"]
    for p, tests in entries:
        assert len(p) == len(tests) == 2
        assert all(type(i) is int and 0 <= i <= N for i in p)
        assert all(len(g) == bins and all(type(v) is int and 0 <= v <= 10000 for v in g)
                   for g in tests)
        rows.append(" ".join(map(str, [*p, *tests[0], *tests[1]])))
    run = subprocess.run([executable], input="\n".join(rows), capture_output=True,
                         text=True, check=True)
    result = [list(map(int, row.split())) for row in run.stdout.splitlines()]
    assert len(result) == len(entries)
    assert all(len(row) == N*N and min(row) >= 0 for row in result)
    return result


def primitive(a, r, intercept, reflected):
    assert 1 <= r <= a <= 3 and gcd(a, r) == 1 and reflected in (0, 1)
    assert -N*r < intercept < N*a
    z = [F(0)]*(N*N)
    start, end = max(0, -intercept), min(N*r, N*a-intercept)
    while start < end:
        i, j = start//r, (start+intercept)//a
        stop = min(end, (i+1)*r, (j+1)*a-intercept)
        # Grid line a*y-r*x=intercept, x and y in cell units.
        z[i*N+(N-1-j if reflected else j)] += F(N*(stop-start), a*r)
        start = stop
    return z


def verify(certificate):
    bins, axes, pivots = (certificate[k] for k in ("bins", "axis", "pivots"))
    assert 1 <= bins <= 240 and (2*SLICES) % bins == 0
    assert len(axes) == N and all(type(a) is int and a >= 0 for a in axes)
    entries = [(p["point"], p["tests"]) for p in pivots]
    ones = [[TEST_SCALE]*bins for _ in range(2)]
    with TemporaryDirectory() as directory:
        exe = Path(directory)/"earlier_lengths"
        subprocess.run(["c++", "-std=c++17", "-O3", "-Wall", "-Wextra", "-Werror",
                        str(HERE/"earlier_lengths.cpp"), "-o", exe], check=True)
        a, b = lengths(exe, [([0, 0], ones), ([N, N], ones)], bins)
        assert sum(a) == 0
        measured = F(sum(b), SLICES*TEST_SCALE*N*TICKS)
        assert F(199, 100) < measured <= 2  # analytic corner integral equals two
        coeffs = lengths(exe, entries, bins)

    cost = F(4*sum(axes), N)
    angular = [0]*(N*N)
    for p, row in zip(pivots, coeffs, strict=True):
        weight = p["weight"]
        assert type(weight) is int and weight > 0
        cost += weight*norm_bound(p["tests"])
        for i, val in enumerate(row):
            angular[i] += weight*val
    line_cover = [F(0)]*(N*N)
    for a, r, intercept, reflected, weight in certificate["lines"]:
        assert type(weight) is int and weight > 0
        cost += 2*weight
        for i, val in enumerate(primitive(a, r, intercept, reflected)):
            line_cover[i] += weight*val

    worst = None
    for i in range(N):
        for j in range(N):
            cell, transpose = N*i+j, N*j+i
            coefficient = axes[i]+axes[j] + (line_cover[cell]+line_cover[transpose])/2
            coefficient += F(N*(angular[cell]+angular[transpose]), 2*SLICES*TEST_SCALE*TICKS)
            coefficient /= WEIGHT_SCALE
            assert coefficient >= 1, ("coverage", i, j, coefficient)
            worst = coefficient if worst is None else min(worst, coefficient)
    cost /= WEIGHT_SCALE
    assert cost < F(1547, 1000), cost
    print(f"{N*N} cells pass. Minimum coverage {float(worst):.11f}.")
    print(f"{len(pivots)} pivot tests and {len(certificate['lines'])} oblique line tests.")
    print(f"Certified cost {cost} < 1.547 ({float(cost):.10f}).")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable the exact comparisons.")
    verify(json.loads((HERE/"dual.json").read_text()))
