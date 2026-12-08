"""Second implementation of the finite and spectral checks. Requires NumPy and gmpy2."""
from argparse import ArgumentParser
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations
import json
from math import isqrt
from pathlib import Path

import gmpy2 as mp
import numpy as np

# Coordinates are complex numbers in the field with basis 1, sqrt(3), sqrt(11), sqrt(33).
ZERO = (0, 0, 0, 0)


def add(x, y):
    return tuple(a+b for a, b in zip(x, y))


def minus(x, y):
    return tuple(a-b for a, b in zip(x, y))


def mul(x, y):
    ans = [0]*4
    for i, a in enumerate(x):
        for j, b in enumerate(y):
            common = i & j
            ans[i ^ j] += a*b*(3 if common & 1 else 1)*(11 if common & 2 else 1)
    return tuple(ans)


def coordinates(p):
    # 12, 12 omega, 12 eta, 12 omega eta, with real and imaginary parts separate.
    basis = [((12,0,0,0), ZERO), ((6,0,0,0),(0,6,0,0)),
             ((10,0,0,0),(0,0,2,0)), ((5,0,0,-1),(0,5,1,0))]
    return [tuple(sum(c*v[k][i] for c, v in zip(p,basis)) for i in range(4)) for k in range(2)]


def dist(p, q):
    x, y = (minus(a,b) for a,b in zip(p,q))
    return add(mul(x,x),mul(y,y))


def isometric(left, right):
    """Search for an explicit distance-matrix isomorphism."""
    n = len(left)
    labels = [sorted(row) for row in right]
    candidates = [[j for j in range(n) if sorted(row) == labels[j]] for row in left]
    order = sorted(range(n), key=lambda i: len(candidates[i]))

    def extend(pairs):
        if len(pairs) == n:
            return True
        i = order[len(pairs)]
        for j in candidates[i]:
            if all(j != v and left[i][u] == right[j][v] for u, v in pairs):
                if extend(pairs+[(i,j)]):
                    return True
        return False
    return extend([])


def finite(patches):
    buckets = defaultdict(list)
    pair_weights = defaultdict(int)
    total = single = 0
    for patch in patches:
        p = [coordinates(v) for v in patch["points"]]
        n = len(p)
        g = [[dist(u,v) for v in p] for u in p]
        masks = np.arange(1<<n, dtype=np.int64)
        for i,j,k in combinations(range(n),3):
            if g[i][j] == g[j][k] == g[k][i] == (144,0,0,0):
                t = (1<<i)|(1<<j)|(1<<k)
                masks = masks[(masks&t) != t]
        if sum(abs(c) for _,c in patch["terms"]) >= 2**62:
            raise ValueError("int64 bound exceeded")
        scores = np.zeros(len(masks), dtype=np.int64)
        for m, c in patch["terms"]:
            scores += c*((masks&m)==m)
            vertices = [i for i in range(n) if m>>i&1]
            if len(vertices) == 1:
                single += c
            elif len(vertices) == 2:
                a,b = vertices
                pair_weights[g[a][b]] += c
            else:
                matrix = tuple(tuple(g[i][j] for j in vertices) for i in vertices)
                invariant = tuple(sorted(tuple(sorted(row)) for row in matrix))
                for group in buckets[invariant]:
                    if isometric(matrix, group[0]):
                        group[1] += c
                        break
                else:
                    buckets[invariant].append([matrix,c])
        maximum = int(np.max(scores))
        print(f'{patch["name"]}: direct sum on {len(masks)} masks gives maximum {maximum}.')
        total += maximum
    if any(c for groups in buckets.values() for _,c in groups):
        raise ValueError("nonzero higher-order class")
    return total, single, {pair:c for pair,c in pair_weights.items() if c}


def as_fraction(value):
    a,b = value.as_integer_ratio()
    return Q(int(a),int(b))


def check_spectrum(pairs, floor):
    precision = 120
    down = mp.context(precision=precision,round=mp.RoundDown)
    up = mp.context(precision=precision,round=mp.RoundUp)
    radii = []
    for (a, zero1, zero2, b), c in pairs.items():
        if zero1 or zero2:
            raise ValueError("unexpected squared distance field")
        with down:
            s_lo = mp.sqrt(33)
        with up:
            s_hi = mp.sqrt(33)
        with down:
            l = mp.sqrt((a+b*(s_lo if b>=0 else s_hi))/144)
        with up:
            h = mp.sqrt((a+b*(s_hi if b>=0 else s_lo))/144)
        radii.append((as_fraction(l),as_fraction(h),c))
    curvature = sum(abs(w)*h*h/2 for l,h,w in radii)
    end = 1
    # Use a separate, coarser envelope on the tail.
    while (min(l for l,_,_ in radii)*end < 1
           or sum(Q(abs(w),isqrt((l*end).numerator//(l*end).denominator))
                  for l,_,w in radii) > -floor):
        end *= 2
    stack = [(Q(0),Q(end))]
    count = 0
    while stack:
        a,b = stack.pop()
        t = (a+b)/2
        value = Q(0)
        slope = Q(0)
        slope_error = Q(0)
        for l,h,w in radii:
            with down:
                x = mp.mpfr(mp.mpq((t*l).numerator,(t*l).denominator))
                jlo = as_fraction(mp.j0(x))
                dlo = as_fraction(mp.j1(x))
            with up:
                jhi = as_fraction(mp.j0(x))
                dhi = as_fraction(mp.j1(x))
            dx = t*h-as_fraction(x)
            value += min(w*(jlo-dx),w*(jhi+dx))
            # |J1| <= 1 and |J1'| = |J0''| <= 1/2 by the angular integral.
            slope -= w*l*dlo
            slope_error += abs(w)*((h-l)+l*(dhi-dlo+dx/2))
        half = (b-a)/2
        if value-(abs(slope)+slope_error)*half-curvature*half*half/2 >= floor:
            count += 1
        elif half < Q(1,1<<23):
            raise ValueError(f"uncertified interval {a} to {b}")
        else:
            stack.extend(((a,t),(t,b)))
    print(f'MPFR midpoint/derivative check: {count} intervals through {end}, plus the tail.')


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("certificate",type=Path,nargs="?",default=Path(__file__).with_name("certificate.json"))
    data = json.loads(parser.parse_args().certificate.read_text())
    bound,single,pairs = finite(data["patches"])
    floor,target = Q(data["spectral_floor"]),Q(data["upper_bound"])
    check_spectrum(pairs,floor)
    excess = sum(pairs.values())-floor
    coeff = single+floor+target*excess
    if excess<0 or coeff<=0 or target*coeff<bound or target>=Q(9,16):
        raise ValueError("density conclusion failed")
    print(f'Second implementation verified {target} with exact margin {target*coeff-bound}.')


if __name__ == "__main__":
    main()
