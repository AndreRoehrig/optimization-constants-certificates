"""Enclose the exponential volume rate of the fixed three-cut Behrend tower."""
from fractions import Fraction as F
from itertools import accumulate
from math import isqrt, lcm

CUTS = ((F(-2383, 10000), F(181, 125)),
        (F(-413, 2000), F(343, 250)),
        (F(-1249, 10000), F(5827, 5000)))
CELLS = 192000
SCALE = 10**10
NOTCH_BINS = 16384


def step(b, free, cut, upper):
    """Return integer cell bounds and a common denominator for one transfer."""
    n = len(b)
    h = F(3, 4*n)
    c, s = cut
    den = lcm(4*n, c.denominator, (s/4).denominator, (s*h).denominator)
    width = int(h*den)
    increment = int(s*h*den)
    quarter = den//4
    low_start = int((c+s/4)*den)
    high_start = int((c-s/4)*den)
    prefix = [0, *accumulate(b)]

    def integral(x):
        cell, remainder = divmod(x, width)
        return prefix[cell]*width + (remainder*b[cell] if remainder else 0)

    def mixed(x):
        if x <= quarter:
            return integral(x)
        return prefix[n//3]*width + (x-quarter)*free

    out = []
    for j in range(n//3):
        left = low_start + j*increment
        right = left + increment
        start, end = (left-quarter, right) if upper else (right-quarter, left)
        out.append(2*max(0, mixed(end)-mixed(max(0, start))))
    total = prefix[-1]*width
    for j in range(n//3, n):
        start = high_start + (j if upper else j+1)*increment
        out.append(total-integral(max(0, start)))
    return out, den


def notch(b, upper):
    """Bound the notch using rectangles in its height coordinate."""
    n = len(b)
    c, slope = CUTS[2]
    beta = c + slope/4
    apex = max(F(0), beta + slope/8 - F(1, 4))
    assert beta >= slope/8 and 0 <= beta <= F(1, 4)
    ticks = 2**24
    ticks_per_length = F(4*n*ticks, 3)
    prefix = [0, *accumulate(b)]

    def integral(position):
        cell, remainder = divmod(position, ticks)
        return prefix[cell]*ticks + remainder*b[cell]

    total = 0
    for j in range(NOTCH_BINS):
        left, right = F(j, 8*NOTCH_BINS), F(j+1, 8*NOTCH_BINS)
        low, high = (left, right) if upper else (right, left)
        # (1-8w)(beta-slope*w) is decreasing and nonnegative on [0,1/8].
        roof = ((1-8*low)*(beta-slope*low)+16*high*apex)/(1+8*low)
        start = max(0, beta+slope*low-F(1, 4))*ticks_per_length
        end = min(F(1, 4), roof)*ticks_per_length
        start = start.__floor__() if upper else start.__ceil__()
        end = end.__ceil__() if upper else end.__floor__()
        if end > start:
            total += integral(end) - integral(start)
    return F(total, 8*NOTCH_BINS) / ticks_per_length


def verify_rate(lam, upper, iterations):
    """Build a profile on this computer, then verify both operator inequalities."""
    p, q = lam.as_integer_ratio()
    b = [SCALE if upper else 0]*CELLS
    for _ in range(iterations):
        image, den = step(b, SCALE, CUTS[0], upper)
        divisor = den*p
        if upper:
            b = [(v*q+divisor-1)//divisor+100 for v in image]
        else:
            b = [max(0, v*q//divisor-100) for v in image]
    image, den = step(b, SCALE, CUTS[0], upper)
    assert min(b) > 0
    residual = (p*den*v-q*s for v, s in zip(b, image, strict=True))
    main_margin = min(residual) if upper else -max(residual)
    assert main_margin >= 0, ("main tower", upper, main_margin)
    side, d1 = step(b, SCALE, CUTS[1], upper)
    final, d2 = step([q*v for v in side], p*d1*SCALE, CUTS[2], upper)
    volume = F(3*sum(final), 4*CELLS*q*d1*d2) + notch(side, upper)/d1
    side_margin = lam**3*SCALE - volume
    if not upper:
        side_margin = -side_margin
    assert side_margin >= 0, ("side tower", upper, float(side_margin/SCALE))
    print(f"{'Upper' if upper else 'Lower'} rate {lam}: "
          f"{CELLS} main cells and the side volume pass.")


def log_interval(x):
    z = (x-1)/(x+1)
    lower = sum(z**(2*i+1)/(2*i+1) for i in range(32))
    error = z**65/(65*(1-z*z))
    return 2*lower, 2*(lower+error)


def behrend_interval(low, high):
    ln2_low, ln2_high = log_interval(F(2))
    a = 8*log_interval(1/high)[0]/ln2_high
    b = 8*log_interval(1/low)[1]/ln2_low
    grid = 10**10
    down = isqrt((a*grid**2).__floor__())
    up = isqrt((b*grid**2).__floor__())+1
    return F(down, grid), F(up, grid)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable the exact comparisons.")
    lower, upper = F("0.560297"), F("0.560313")
    verify_rate(lower, False, 72)
    verify_rate(upper, True, 52)
    c_low, c_high = behrend_interval(lower, upper)
    print(f"Fixed-tower exponent in [{float(c_low):.10f}, {float(c_high):.10f}]")
