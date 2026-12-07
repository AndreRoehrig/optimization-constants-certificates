"""Exact arithmetic for the two-colour neighbourhood lemma in README.md."""
from fractions import Fraction
from math import comb


def reciprocal_root_ceiling(value, power):
    """Smallest multiple of 10^-8 whose power times value is at least one."""
    scale = 10**8
    threshold = value.denominator * scale**power
    low, high = 0, scale
    while value.numerator * high**power < threshold:
        high *= 2
    while high - low > 1:
        mid = (low + high) // 2
        if value.numerator * mid**power >= threshold:
            high = mid
        else:
            low = mid
    result = Fraction(high, scale)
    assert value * result**power >= 1
    return result


def rooted_sum(red, blue, order):
    if red == blue:
        return red / (2 ** (order - 1))
    exponent = order - 1
    x = reciprocal_root_ceiling(red, exponent)
    y = reciprocal_root_ceiling(blue, exponent)
    # Round each intermediate result down to keep fractions short.
    lower = 1 / (x + y)**exponent
    return Fraction((lower * 10**18).__floor__(), 10**18)


def rooted_bounds(c57, published_floor, pinho_floor):
    # Theorem 1.4 and Theorem 1.2 of Parczyk–Pokutta–Spiegel–Szabó.
    c35 = Fraction(24011, 3**12)
    c45 = Fraction(7688, 10**6)
    c55 = Fraction(1524, 10**6)
    c26 = Fraction(1, comb(6, 2))
    c36 = rooted_sum(c26, c35, 6)
    c46 = rooted_sum(c36, c45, 6)
    c56 = rooted_sum(c46, c55, 6)
    c66 = rooted_sum(c56, c56, 6)
    pinho = Fraction(8280981029, 250000000000000)
    for name, child, target in (
        ("Published inputs", c66, published_floor),
        ("With the six-clique certificate", pinho, pinho_floor),
    ):
        c67 = rooted_sum(c57, child, 7)
        result = rooted_sum(c67, c67, 7)
        assert result >= target
        print(f"{name}: C89d >= {target} = {float(target):.12g} "
              f"({float(target * comb(491, 6)):,.2f} times the catalogue).")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable all checks.")
    rooted_bounds(Fraction(1978, 99*10**7), Fraction(18577, 10**14), Fraction(16877, 10**13))
