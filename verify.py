"""Replay the algebra of the 219-position construction with exact arithmetic.
Default is standard library only. Add --field for a separate exhaustive test in F_125.
No random input, generated Lean tables or precomputed certificates are used.
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as Q
from itertools import product, permutations
from math import prod

# (power, polynomial degree, integer weight). The short list is first.
ROW = (
    ((0, 1, -1), (1, 2, -1), (2, 0, 1)),
    ((0, 1,  1), (0, 3, 1), (1, 4, -1), (2, 0, 1)),
    ((0, 3, -1), (0, 1, 1), (1, 4,  1), (2, 0, 1)),
)
TOP = ((2, 0, 1), (1, 38, 6), (0, 1, -1))
H = 218


def require(test, message):
    if not test:
        raise ValueError(message)


def terms(j):
    """Ordinary terms, retaining the trace index as a formal variable."""
    z, shift, sign = TOP[j]
    for (x, a, c), (y, b, d) in product(ROW[j], repeat=2):
        for i in range(3 if j < 2 else 5):
            place = (i if j < 2 else 4-i) + 5*a + 30*b + shift
            yield place, (x, y, z), i, c*d*sign


def parity(perm):
    return prod(-1 if x > y else 1 for i, x in enumerate(perm) for y in perm[i+1:])


def symbolic():
    rows = [list(terms(j)) for j in range(3)]
    degrees = [max(t[0] for t in row) for row in rows]
    require(degrees == [72, 180, 145], 'unexpected row degrees')
    require(degrees[0]+degrees[2] < H, 'control can interfere')
    require([[t[1:] for t in row if t[0] == 0] for row in rows]
            == [[((2, 2, 2), 0, 1)], [], []], 'unexpected constant column')
    signed = Counter()
    for a, b, c in product(*rows):
        if a[0]+b[0]+c[0] != H:
            continue
        require(a[2]+b[2] == c[2], 'trace convolution')
        signed[a[2], b[2], c[2], (a[1], b[1], c[1])] += a[3]*b[3]*c[3]
    coefficients = Counter()
    for (u, v, s, powers), weight in signed.items():
        coefficients[u, v, s] += bool(weight)
    require(coefficients == Counter({(i, j, i+j): 36 for i, j in product(range(3), repeat=2)}),
            'bad trace support')
    target = Counter()
    for left, middle in product(permutations(range(3)), repeat=2):
        key = tuple(zip(left, middle, (2, 1, 0)))
        for u, v in product(range(3), repeat=2):
            target[u, v, u+v, key] = -6*parity(left)*parity(middle)
    require(signed == target, 'selected polynomial differs before alternation')
    # The trace sum allows each triple of coordinates to be replaced by the
    # trace of one product. Use the (0,0,0) block as its common coefficient.
    alternated = Counter()
    for (u, v, s, powers), weight in signed.items():
        if u or v or s:
            continue
        for perm in permutations(range(3)):
            alternated[tuple(powers[i] for i in perm)] += parity(perm)*weight
    expected = Counter()
    for triple in product(permutations(range(3)), repeat=3):
        expected[tuple(zip(*triple))] = 6*prod(map(parity, triple))
    require(alternated == expected, 'alternated coefficients differ from 6 times the norm')
    print('Checked', prod(map(len, rows)), 'ordinary triples, 9 trace blocks, 216 norm monomials.')
    print('Degrees', degrees, 'and control exclusion at degree', H, 'pass.')


def scales():
    # Powers of the prime in B, h, tau, q, L, X and the volume quotient.
    B, L = 6, 3
    h, tau = 1+H*B, H*B
    q = 6*h
    X = L+h+q
    alpha = Q(3*X-tau, 2)
    require((h, tau, q, X, alpha) == (1309, 1308, 7854, 9166, 13095), 'powers')
    eta = Q(1, 6549)
    gamma = alpha*eta/(2-eta)
    require(gamma == Q(13095, 13097), 'sample multiplier')
    require(2*gamma/(gamma+alpha) == eta and 2/(1+alpha) == Q(1, 6548), 'saving')
    pair = gamma+alpha+2*h-2*q-2*L
    triple = 2*(gamma+alpha)+h-3*X-3
    require(pair == gamma-1 < 0 and triple == 2*(gamma-1) < 0, 'deletion estimates')
    require(eta > Q(1,16178) > Q(2305843009213693952,37303928203059140787811), 'comparison')
    print('Sample exponent', alpha, '+ gamma. For gamma =', gamma, 'the saving is', eta)
    print('Normalized pair and triple powers', pair, triple, '(before logarithms).')


def field():
    """Build the complete polynomials independently by field operations."""
    import numpy as np
    p = 5
    require(all((i**3+i+1) % p for i in range(p)), 'reducible cubic')
    t = (0, 1, 0)

    def mul(a, b):
        d = [0]*5
        for i, j in product(range(3), repeat=2):
            d[i+j] += a[i]*b[j]
        for j in (4, 3):  # t^3 = -t-1
            d[j-2] -= d[j]
            d[j-3] -= d[j]
        return tuple(i % p for i in d[:3])

    def power(a, e):
        if not e:
            return 1, 0, 0
        s = power(mul(a, a), e//2)
        return mul(a, s) if e % 2 else s

    def trace(a):
        return (3*a[0]-2*a[2]) % p

    def norm(a):
        value = power(a, 1+p+p*p)
        require(value[1:] == (0,0), 'norm outside prime field')
        return value[0]

    points = list(product(range(p), repeat=3))
    rows = np.zeros((3, len(points), H+1), dtype=np.int32)
    for i, x in enumerate(points):
        for j, (top, shift, w) in enumerate(TOP):
            for (a, b, c), (d, e, f) in product(ROW[j], repeat=2):
                value = power(x, a+p*d+p*p*top)
                for k in range(5 if j == 2 else 3):
                    v = trace(mul(power(t, 4-k), value)) if j == 2 else value[k]
                    rows[j, i, shift+5*b+30*e+k] += c*f*w*v
        rows[1, i, 0] += x[0]*norm(x)**2
        require(list(rows[:, i, 0] % p) == [norm(x)**2 % p, x[0]*norm(x)**2 % p, 0],
                'constant column')
    A, B, C = rows % p
    # Exact int32. Even after alternation, 6*219^2*4^3 < 2^31.
    pairs = np.zeros((125, 125, H+1), dtype=np.int32)
    for u in np.nonzero(A.any(axis=0))[0]:
        for v in np.nonzero(B.any(axis=0))[0]:
            if u+v <= H:
                pairs[:, :, H-u-v] += np.outer(A[:, u], B[:, v])
    values = (pairs.reshape(-1, H+1) @ C.T).reshape(125, 125, 125)
    det = sum(parity(perm)*values.transpose(perm) for perm in permutations(range(3)))
    D = np.array([[norm(tuple((b-a) % p for a,b in zip(x,y))) for y in points]
                  for x in points], dtype=np.int32)
    want = 18*D[:, :, None]*D[:, None, :]*D[None, :, :]
    require(np.array_equal(det % p, want % p), 'finite-field determinant')
    require(np.count_nonzero(det % p) == 125*124*123, 'distinct triples')
    print('All', det.size, 'ordered triples in the cubic field over F_5 match 18 Norm(V).')


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--field', action='store_true', help='also check all triples over F_125 with NumPy')
    args = parser.parse_args()
    symbolic()
    scales()
    if args.field:
        field()
