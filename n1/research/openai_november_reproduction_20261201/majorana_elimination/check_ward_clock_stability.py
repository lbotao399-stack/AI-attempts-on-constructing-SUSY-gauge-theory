"""Rational enclosures of the two spin Grams on the positive transfer controls."""
from fractions import Fraction as Q
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_winding_origins import add, difference, times


def point(x):
    return Q(x), Q(x)


def reciprocal(bounds):
    lo, hi = bounds
    assert lo > 0
    return 1 / hi, 1 / lo


def power(bounds, order):
    lo, hi = bounds
    assert lo >= 0
    return lo**order, hi**order


def root(k):
    lo, hi = 0, 1 << 72
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if 2 * mid**k < 1 << (72*k):
            lo = mid
        else:
            hi = mid
    return Q(lo, 1 << 72), Q(hi, 1 << 72)


def check(k, h):
    z = root(k)
    r = times(point(Q(1, 8)), power(z, 4))
    divisor = reciprocal(times(point(2), add(point(1), r)))

    def polynomials(u):
        signed = times(difference(point(1), u), difference(u, r))
        unsigned = times(add(point(1), u), add(u, r))
        return (power(times(divisor, signed), h),
                add(power(times(divisor, unsigned), h), u))

    contrast, current = [], []
    for step in [-1, 0, 1]:
        shift = {1: z, 0: point(1), -1: reciprocal(z)}[step]
        forward = times(point(Q(1, 2)), shift)
        backward = times(times(point(2), r), reciprocal(shift))
        f, p = polynomials(forward)
        reflected_f, reflected_p = polynomials(backward)
        contrast.append(difference(f, reflected_f))
        current.append(add(p, reflected_p))
    half = point(Q(1, 2))
    dp = times(half, difference(current[2], current[0]))
    da = times(half, difference(contrast[2], contrast[0]))
    assert dp[1] < -Q(1, 8*k)
    assert da[1] < -Q(h, 200*k*16**(h-1))
    denominator = times(point(-2), times(current[1], dp))
    assert denominator[0] > Q(1, 8*k)
    numerator = times(point(-2), times(dp, da))  # plus model
    assert numerator[1] < 0
    if h == k.bit_length() - 1:
        assert numerator[1] < -Q(h, 800*k**6)
    scaled = times(point(-3*(k+4)), times(numerator, reciprocal(denominator)))
    assert scaled[0] > Q(3*h, 800*16**(h-1))
    print('N', 3*(k+4), 'h', h, 'floor(log2 magnitude of physical-unit ratio)', end=' ')
    exponent = 0
    while scaled[1] < Q(2)**exponent:
        exponent -= 1
    assert Q(2)**exponent <= scaled[0] <= scaled[1] < Q(2)**(exponent+1)
    print(exponent)


if __name__ == '__main__':
    for k in (32, 64, 128, 256):
        for h in (2, k.bit_length()-1):
            check(k, h)
