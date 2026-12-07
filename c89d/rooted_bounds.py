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


def check_record(c57, target):
    six = Fraction(8280981029, 250000000000000)
    c67 = rooted_sum(c57, six, 7)
    result = rooted_sum(c67, c67, 7)
    assert result >= target
    print(f"F(6,7) >= {c67}")
    print(f"C89d >= {target} = {float(target):.12g} "
          f"({float(target * comb(491, 6)):,.2f} times the catalogue).")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable all checks.")
    check_record(Fraction(19779979, 9825630000000), Fraction(42389, 25000000000000))
