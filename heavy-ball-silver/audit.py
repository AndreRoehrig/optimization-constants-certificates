"""Exact finite examples of the staggered-launch argument, using only integers.

The general result is proved in Lean. Run with uv run --no-project audit.py.
"""
from math import isqrt


def divide(x, d):
    q, r = divmod(x, d)
    assert not r
    return q


def example(L, overstretch=False):
    """One grid. All positions, velocities and gradients are in units of 1/D."""
    assert L in (1, 2, 4)
    den = 204800 * L**5
    k = (1024 if overstretch else 4096) * L  # h = 1/k
    D = (32 * den)**(56*L + 1) * (64*k)
    y, z, v, w = 0, -3*L*D, D, D
    x, a, u, r = 0, 0, D, D
    samples, path = [], []
    for i in range(56*L + 1):
        p, q = max(0, y), max(0, z)
        P = p + divide(p, k)
        gx, gy = divide(P, 32), divide(q, 32)
        value = divide(P*P + q*q, 64)  # in units of 1/D²
        assert min(gx, gy, value) >= 0
        assert x == y + divide(y-i*D, k) and a == z + 3*L*D
        assert u == v + divide(v-D, k) and r == w
        samples.append((x, a, gx, gy, value))
        path.append((p, q, u, r))
        if i > 3*L and p == q == 0:
            break
        # Unit spacing, m_i = (1-i/(25600 L³))/(8 L²).
        num = 25600 * L**3 - i
        assert num > 0
        v -= divide(p*num, 32*den)
        w -= divide(q*num, 32*den)
        u -= divide(gx*num, den)
        r -= divide(gy*num, den)
        y, z, x, a = y+v, z+w, x+u, a+r
    assert samples[-1][2:] == (0, 0, 0)
    assert 0 < -v < D and 0 < -w < D
    b, c = -u, -r
    B, C = b*b + c*c + D*(b+c), 2*D*D + D*(b+c)
    assert b > -v and c == -w
    assert (b+c)*(10000*L) > 2*D*(10000*L+1)
    assert B*(20000*L)**2 > C*(20000*L+1)**2
    # Unequal final speeds. Check the Gram identity after clearing denominators.
    assert C*b*b + (b+c)*D*(D+c)**2 + B*D**2 == C*B
    assert C*c*c + (b+c)*D*(D+b)**2 + B*D**2 == C*B
    assert B*D**2 + C*b*c == (b+c)*D*(D+c)*(D+b)
    return D, B, C, path, samples


def first_failure(samples):
    for i, (x, a, gx, gy, value) in enumerate(samples):
        for j, (X, A, G, H, target) in enumerate(samples):
            if target - value - gx*(X-x) - gy*(A-a) < 2*((gx-G)**2 + (gy-H)**2):
                return i, j
    return None


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    total = 0
    for L in (1, 2, 4):
        D, B, C, path, samples = example(L)
        assert first_failure(samples) is None
        total += len(samples)**2
        _, _, _, _, invalid = example(L, overstretch=True)
        failure = first_failure(invalid)
        assert failure is not None
        ppm = isqrt(10**12 * B // C) - 10**6
        print(f"L={L}   {len(samples)} nodes   gain ≥ {ppm} ppm   "
              f"excessive tilt fails at {failure}")
    print(f"{total:,} ordered pairs passed. All three negative controls failed as expected.")
