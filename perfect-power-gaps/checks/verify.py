"""Integer cross-checks for the perfect-power gap proof. Python 3.10+, standard library."""

from collections import defaultdict
from math import gcd, isqrt, prod

LIMIT = 10**10
PELL_TERMS = 200
ROOT_TERMS = 32


def representations(limit):
    """Enumerate by base and repeated multiplication, merging equal values."""
    found = defaultdict(list)
    for a in range(2, isqrt(limit) + 1):
        x, i = a*a, 2
        while x <= limit:
            found[x].append((a, i))
            x *= a
            i += 1
    return found


def successor(x):
    """Independently minimize over exponents, finding each base by bisection."""
    best = (isqrt(x) + 1)**2
    k = 3
    while 2**k < best:
        left, right = 1, 1 << ((x.bit_length() + k - 1)//k)
        while left + 1 < right:
            m = (left + right)//2
            if m**k > x:
                right = m
            else:
                left = m
        assert left**k <= x < right**k
        best = min(best, right**k)
        k += 1
    return best


def primes_through(n):
    sieve = bytearray([1])*(n+1)
    for d in range(2, n+1):
        if sieve[d]:
            yield d
            for k in range(d*d, n+1, d):
                sieve[k] = 0


def factors(n, primes):
    assert 1 <= n <= LIMIT
    result = set()
    for p in primes:
        if p*p > n:
            break
        if n % p == 0:
            result.add(p)
            while n % p == 0:
                n //= p
    if n > 1:
        result.add(n)
    return result


def test_powers():
    powers = representations(LIMIT)
    xs = sorted(powers)
    assert xs[:6] == [4, 8, 9, 16, 25, 27]
    assert sorted(powers[64]) == [(2, 6), (4, 3), (8, 2)]
    assert xs[-1] == LIMIT
    primes = list(primes_through(isqrt(LIMIT)))
    nonprimitive = presentations = 0
    for x, y in zip(xs, xs[1:]):
        assert successor(x) == y
        d, g = y-x, gcd(x, y)
        u, v, w = x//g, d//g, y//g
        nonprimitive += int(g > 1)
        assert u + v == w and gcd(u, v) == 1 and g*v == d
        radical = prod(factors(u, primes) | factors(v, primes) | factors(w, primes))
        for a, i in powers[x]:
            for b, j in powers[y]:
                presentations += 1
                assert (a*v*b) % radical == 0 and g*radical <= a*d*b
                if i % 2 == 0 and j % 2 == 0:
                    assert d*d >= y
                else:
                    assert (a*b)**6 <= y**5
                    if {i, j} != {2, 3}:
                        assert (a*b)**10 <= y**7
    print(f"Distinct powers from 4 through {LIMIT:,} = {len(xs):,}")
    print(f"Successors checked = {len(xs)-1:,}, noncoprime pairs = {nonprimitive:,}")
    print(f"Radical and spacing checks over presentations = {presentations:,}")


def pell_pairs(count):
    z = w = 1
    for _ in range(count):
        assert z*z + 1 == 2*w*w
        a = 2*(z*z + 6*z + 4)
        b = 4*w*(z*z + 9*z + 19)
        yield z, w, a, b, a**3, b*b
        z, w = 3*z + 4*w, 2*z + 3*w


def test_pell():
    misses = []
    for index, (z, w, a, b, x, y) in enumerate(pell_pairs(PELL_TERMS), start=1):
        assert z**6 <= x < y and y-x == 216*(2*z + 11) <= 2808*z
        if index <= ROOT_TERMS:
            s = successor(x)
            assert x < s <= y
            if s != y:
                misses.append(index)
            if index <= 3:
                print(f"Pell term {index}   x = {x:,}   next = {s:,}   y = {y:,}")
    assert misses == [1, 2]
    print(f"Pell identities checked = {PELL_TERMS}")
    print(f"Terms 1 through {ROOT_TERMS} with an intervening power = {misses}")


def test_birch():
    for t in range(3, 600, 6):
        a, ra = divmod(t*(t**9 + 6*t**6 + 15*t**3 + 12), 9)
        b, rb = divmod(2*t**15 + 18*t**12 + 72*t**9 + 144*t**6 + 135*t**3 + 27, 54)
        assert ra == rb == 0
        assert 108*(b*b - a**3) == 3*t**6 + 14*t**3 + 27
    print("Birch–Chowla–Hall–Schinzel identities checked = 100")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    test_birch()
    test_pell()
    test_powers()
    print("All finite checks passed.")
