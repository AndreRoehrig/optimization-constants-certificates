"""Check a unit-equilateral-triangle density certificate using integer arithmetic."""
from argparse import ArgumentParser
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
import json
from math import factorial, isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent
UNIT = (144, 0)
RAD_SCALE = 1 << 80
VALUE_SCALE = 1 << 44
ARG_SCALE = 1 << 36


def require(condition, message):
    if not condition:
        raise ValueError(message)


def squared_distance(p, q):
    """Return (a,b) for 144 times the squared distance, a + b sqrt(33)."""
    a, b, c, d = (x - y for x, y in zip(p, q))
    u, v, w = 12*a + 6*b + 10*c + 5*d, 6*b + 5*d, 2*c + d
    return u*u + 33*d*d + 3*v*v + 11*w*w, 2*(v*w-u*d)


def product(x, y):
    a, b = x
    c, d = y
    return a*c + 33*b*d, a*d + b*c


def collinear(x, y, z):
    term = tuple(a+b-c for a, b, c in zip(x, y, z))
    return tuple(4*v for v in product(x, y)) == product(term, term)


def shape(vertices, distances):
    """Complete congruence invariant, including reflections and collinear subsets."""
    n = len(vertices)
    if n <= 3:
        return n, tuple(sorted(distances[i][j] for i, j in combinations(vertices, 2)))
    pairs = [(distances[i][j], i, j) for i, j in combinations(vertices, 2)]
    distinguished = max(label for label, _, _ in pairs)
    signatures = []
    for label, a, b in pairs:
        if label != distinguished:
            continue
        for i, j in ((a, b), (b, a)):
            third = [k for k in vertices if not collinear(label, distances[i][k], distances[j][k])]
            anchors = [(i,j,k) for k in third] or [(i,j)]
            for points in anchors:
                frame = tuple(distances[u][v] for u, v in combinations(points, 2))
                image = tuple(sorted(tuple(distances[u][v] for u in points) for v in vertices))
                signatures.append((len(points), frame, image))
    return n, min(signatures)


def patch_bound(patch, totals):
    points = patch["points"]
    n = len(points)
    require(1 <= n <= 24 and all(len(p) == 4 and all(type(x) is int for x in p) for p in points),
            "invalid coordinates")
    distances = [[squared_distance(p, q) for q in points] for p in points]
    require(all(distances[i][j] != (0, 0) for i, j in combinations(range(n), 2)), "repeated point")
    triangles = [sum(1 << i for i in t) for t in combinations(range(n), 3)
                 if all(distances[i][j] == UNIT for i, j in combinations(t, 2))]
    scores = [0] * (1 << n)
    seen = set()
    for mask, coefficient in patch["terms"]:
        require(type(mask) is int and 0 < mask < 1 << n and mask not in seen, "invalid monomial")
        require(type(coefficient) is int and coefficient != 0, "invalid coefficient")
        seen.add(mask)
        scores[mask] = coefficient
        vertices = [i for i in range(n) if mask & (1 << i)]
        totals[shape(vertices, distances)] += coefficient
    # Subset zeta transform: scores[m] becomes the sum over every subset of m.
    for i in range(n):
        bit = 1 << i
        for start in range(bit, 1 << n, 2*bit):
            for mask in range(start, start+bit):
                scores[mask] += scores[mask-bit]
    allowed = [m for m in range(1 << n) if all(m & t != t for t in triangles)]
    return max(scores[m] for m in allowed), len(allowed), len(triangles)


def radius_bounds(pair):
    """Outward dyadic bounds on sqrt((a+b sqrt(33))/144)."""
    a, b = pair
    scale2 = RAD_SCALE**2
    root = isqrt(33 * scale2**2)
    lo, hi = sorted((b*root, b*(root+1)))
    return isqrt((a*scale2+lo)//144), isqrt((a*scale2+hi)//144)+1


def ceil_div(a, b):
    return -((-a)//b)


# |J0^(k)| <= 1 from the integral over the unit circle.
TAYLOR_DEGREE = 20
TAYLOR_SCALE = 1 << 82


def at_integer(center, order):
    """Enclose J0 or J1 at an integer using its alternating power series."""
    scale = 1 << (2*center + 120)
    lo = hi = term_lo = term_hi = scale if order == 0 else center*scale//2
    k = 0
    while True:
        k += 1
        divisor = 4*k*(k+order)
        term_lo = term_lo*center**2//divisor
        term_hi = ceil_div(term_hi*center**2, divisor)
        if divisor >= center**2 and term_hi <= scale >> 94:
            lo -= term_hi
            hi += term_hi
            break
        if k % 2:
            lo, hi = lo-term_hi, hi-term_lo
        else:
            lo, hi = lo+term_lo, hi+term_hi
    return lo*TAYLOR_SCALE//scale, ceil_div(hi*TAYLOR_SCALE, scale)


@lru_cache(maxsize=None)
def taylor_at(center):
    """Enclose J0's Taylor coefficients about the nearest integer."""
    if center == 0:
        coefficients = []
        for n in range(TAYLOR_DEGREE+1):
            if n % 2:
                coefficients.append((0,0))
            else:
                k = n//2
                den = 4**k * factorial(k)**2
                num = (-1)**k * TAYLOR_SCALE
                coefficients.append((num//den,ceil_div(num,den)))
        return coefficients
    j, k = at_integer(center, 1)
    coefficients = [at_integer(center, 0), (-k,-j)]
    for n in range(TAYLOR_DEGREE-1):
        prev = coefficients[n-1] if n else (0,0)
        denominator = center*(n+2)*(n+1)
        # (c+s)y''+y'+(c+s)y = 0, with c=center.
        numerators = [-(n+1)**2*coefficients[n+1][i] - center*coefficients[n][i] - prev[i]
                      for i in (1,0)]
        coefficients.append((numerators[0]//denominator,ceil_div(numerators[1],denominator)))
    return coefficients


@lru_cache(maxsize=131072)
def bessel_series(argument):
    """Enclose J0(argument/ARG_SCALE) using a certified local Taylor polynomial."""
    if not argument:
        return VALUE_SCALE, VALUE_SCALE
    center = (argument+ARG_SCALE//2)//ARG_SCALE
    step = argument-center*ARG_SCALE
    coefficients = taylor_at(center)
    lo, hi = coefficients[-1]
    for a,b in reversed(coefficients[:-1]):
        left,right = sorted((lo*step,hi*step))
        lo, hi = a+left//ARG_SCALE, b+ceil_div(right,ARG_SCALE)
    n = TAYLOR_DEGREE+1
    remainder = ceil_div(TAYLOR_SCALE, 2**n*factorial(n))
    return (lo-remainder)*VALUE_SCALE//TAYLOR_SCALE, ceil_div((hi+remainder)*VALUE_SCALE,TAYLOR_SCALE)


def spectral_check(weights, floor, evaluator=bessel_series):
    """Certify sum w_i J0(r_i t) >= floor for every t >= 0."""
    radii = [(radius_bounds(pair), w) for pair, w in sorted(weights.items()) if w]
    require(floor < 0 and radii, "expected a negative spectral floor and nonempty spectrum")
    # For r*t >= 1, |J0(r*t)| <= 1/sqrt(r*t).
    tail = 1
    while True:
        if all(lo*tail >= RAD_SCALE for (lo, _), _ in radii):
            envelope = sum(Fraction(abs(w)*RAD_SCALE, isqrt(lo*tail*RAD_SCALE))
                           for (lo, _), w in radii)
            if envelope <= -floor:
                break
        tail *= 2
    curvature = sum(Fraction(abs(w)*hi**2, 2*RAD_SCALE**2) for (_, hi), w in radii)

    @lru_cache(maxsize=None)
    def lower(t):
        value = 0
        for (lo, hi), w in radii:
            den = t.denominator * RAD_SCALE
            argument = (t.numerator * lo * ARG_SCALE) // den
            err = ceil_div((t.numerator*hi*ARG_SCALE-argument*den)*VALUE_SCALE, den*ARG_SCALE)
            left, right = evaluator(argument)
            value += w*(left-err if w>0 else right+err)
        return Fraction(value, VALUE_SCALE)

    pending = [(Fraction(0), Fraction(tail))]
    accepted = 0
    while pending:
        a, b = pending.pop()
        low = min(lower(a), lower(b))
        if low-curvature*(b-a)**2/8 >= floor:
            accepted += 1
            continue
        require(low >= floor and b-a > Fraction(1, 1 << 24),
                f"spectral floor fails or cannot be certified on [{a}, {b}]")
        mid = (a+b)/2
        pending.extend(((a, mid), (mid, b)))
    return tail, accepted


def verify(data, evaluator=bessel_series, output=print):
    totals = defaultdict(int)
    bound = 0
    for patch in data["patches"]:
        score, count, triangles = patch_bound(patch, totals)
        bound += score
        output(f'{patch["name"]}: {len(patch["points"])} points, {triangles} triangles, '
               f'{count} admissible masks, maximum {score}')
    require(all(v == 0 for k, v in totals.items() if k[0] >= 3), "higher-order moments did not cancel")
    single = totals[(1, ())]
    pairs = {k[1][0]: v for k, v in totals.items() if k[0] == 2 and v}
    floor = Fraction(data["spectral_floor"])
    tail, cells = spectral_check(pairs, floor, evaluator)
    output(f'Spectral floor {floor} on [0, {tail}] via {cells} dyadic intervals, plus the analytic tail.')
    at_zero = sum(pairs.values())
    target = Fraction(data["upper_bound"])
    require(0 < target < Fraction(9, 16), "target must improve the published 9/16")
    require(at_zero >= floor, "invalid zero-frequency excess")
    factor = single + floor + target*(at_zero-floor)
    require(factor > 0 and target*factor >= bound, "requested density does not follow")
    output(f'K = {single}, H(0) = {at_zero}, B = {bound}, distinct radii = {len(pairs)}.')
    output(f'Exact margin at {target}: {target*factor-bound}.')
    output(f'Verified upper Banach density at most {target}.')


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("certificate", nargs="?", type=Path, default=HERE/"certificate.json")
    args = parser.parse_args()
    verify(json.loads(args.certificate.read_text()))
