"""Independent order-23 interval quadrature for the 16*pi^2 Wilson axial integral."""

from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import factorial, inf, nextafter

import numpy as np
import sympy as sp

ORDER = 23
GRID = 2**59


def fraction(q):
    return F(int(q.p), int(q.q))


def float_bounds(lo, hi):
    return np.array([nextafter(float(lo), -inf), nextafter(float(hi), inf)])


def gauss():
    z = sp.Symbol("z")
    poly = sp.Poly(sp.legendre(ORDER, z), z)
    previous = [fraction(x) for x in sp.Poly(sp.legendre(ORDER-1, z), z).all_coeffs()]
    roots = poly.intervals(eps=sp.Rational(1, 2**110))
    assert len(roots) == ORDER
    values = []
    for (a, b), multiplicity in roots:
        assert multiplicity == 1 and -1 < a <= b < 1
        assert a == b == 0 or poly.eval(a) * poly.eval(b) < 0
        a, b = fraction(a), fraction(b)
        lower = upper = F(0)
        for coefficient in previous:
            candidates = (a*lower, a*upper, b*lower, b*upper)
            lower, upper = min(candidates) + coefficient, max(candidates) + coefficient
        assert lower * upper > 0
        maxroot, minroot = max(abs(a), abs(b)), max(0, a, -b)
        # Legendre recurrence gives P'_n(x_i) = n P_(n-1)(x_i)/(1-x_i^2).
        wl = 2 * (1 - maxroot**2) / (ORDER**2 * max(lower**2, upper**2))
        wu = 2 * (1 - minroot**2) / (ORDER**2 * min(lower**2, upper**2))
        values.append((a, b, wl, wu))
    return values


def panels(data, count):
    nodes, weights = [], []
    for i in range(count):
        for lo, hi, wl, wu in data:
            nodes.append(float_bounds((1 + 2*i + lo)/(2*count), (1 + 2*i + hi)/(2*count)))
            weights.append(float_bounds(wl/(2*count), wu/(2*count)))
    return np.array(nodes).T, np.array(weights).T


def atan_pair(q):
    terms = [F((-1)**k, (2*k+1)*q**(2*k+1)) for k in range(42)]
    return sum(terms), sum(terms[:-1])


def pi_interval():
    f, v = atan_pair(5), atan_pair(239)
    return float_bounds(16*f[0]-4*v[1], 16*f[1]-4*v[0])


def down(value):
    return np.nextafter(value, -np.inf)


def up(value):
    return np.nextafter(value, np.inf)


def sinc_bounds(xs, ts, pi):
    zl = down(down(xs[0][:, None] * ts[0]) * pi[0]) / 2
    zh = up(up(xs[1][:, None] * ts[1]) * pi[1]) / 2
    lo, hi = down(zl*zl), up(zh*zh)
    assert np.min(lo) > 0 and np.max(zh) < 2
    def horner(last):
        value = F((-1)**last, factorial(2*last+1))
        left, right = float_bounds(value, value)
        for k in reversed(range(last)):
            c = F((-1)**k, factorial(2*k+1))
            cl, cu = float_bounds(c, c)
            # lo and hi are nonnegative. Choose each extremum by operand sign.
            left = down(down(left * np.where(left >= 0, lo, hi)) + cl)
            right = up(up(right * np.where(right >= 0, hi, lo)) + cu)
        return left, right
    lower, upper = horner(13)[0], horner(14)[1]
    assert np.min(lower) > F(1, 2) and np.max(upper) < 2
    l = down(ts[0] * lower)
    u = up(ts[1] * upper)
    return down(l*l), up(u*u)


def sum_interval():
    data = gauss()
    pi = pi_interval()
    x, wx = panels(data, 16)
    t, wt = panels(data, 4)
    t = np.column_stack([t, [1, 1]])
    ul, uu = sinc_bounds(x, t, pi)
    i0, i1, i2 = np.array(list(combinations_with_replacement(range(len(wt[0])), 3))).T
    mult = np.where(i0 == i2, 1, np.where((i0 == i1) | (i1 == i2), 3, 6))
    weights = [rounding(rounding(rounding(side[i0] * side[i1]) * side[i2]) * mult)
               for rounding, side in zip((down, up), wt)]
    result = [0, 0]
    for index in range(len(x[0])):
        for side in (0, 1):
            larger = (up, down)[side]
            smaller = (down, up)[side]
            row = (uu, ul)[side][index]
            nums = [row[-1], row[i0], row[i1], row[i2]]
            g = nums[0]
            for u in nums[1:]:
                g = larger(g + u)
            terms = [larger(nums[i] * nums[k]) for i, k in combinations_with_replacement(range(4), 2) if i != k]
            pairs = terms[0]
            for term in terms[1:]:
                pairs = larger(pairs + term)
            angle = larger(pi[1-side] * x[1-side, index])
            h = larger(g + larger((larger(angle * angle)/2) * pairs))
            value = smaller(smaller(1/g) + smaller(2/h))
            value = smaller(smaller(smaller(64*x[side, index]*wx[side, index]) * weights[side]) * value)
            # Binary scaling is exact. Check conversion before taking integer sums.
            value = (np.floor, np.ceil)[side](GRID * value)
            assert np.isfinite(value).all() and value.min() >= 0 and value.max() < 2**62//2048
            integers = value.astype(np.int64)
            result[side] += sum(int(integers[i:i+2048].sum()) for i in range(0, len(integers), 2048))
    remainder = F(16*2048, 2**(2*ORDER-1))
    return F(result[0], GRID)-remainder, F(result[1], GRID)+remainder


if __name__ == "__main__":
    low, high = sum_interval()
    original_low = F(231641348761745299, 4503599627370496)
    original_high = F(231641348930457943, 4503599627370496)
    assert original_low < low < high < original_high
    print(f"Independent strict rational enclosure [{low}, {high}]")
