"""Independent rational checks of the shifted series and the signed test.

The common factor exp(-abs(t)*M) cancels. All remaining exponentials
are enclosed by rational partial sums with a geometric tail. These
finite examples do not estimate the interacting marked integral.
"""
from fractions import Fraction as Q
from math import ceil, comb, factorial


def require(condition):
    if not condition:
        raise ArithmeticError("moment test failed")


def poly(x, m):
    return sum(x**j / factorial(j) for j in range(m))


def exp_bounds(x, m):
    """Use m terms. Subsequent term ratios are bounded by x/(m+1)."""
    require(0 <= x < m + 1)
    lo = poly(x, m)
    return lo, lo + x**m / factorial(m) / (1 - x / (m + 1))


def test(M, t, r, support, weights):
    require(r > 0 and len(support) == len(weights))
    require(all(abs(s) <= M for s in support))
    shift = abs(t) * M
    m = 1 + ceil((1 + r) * 2 * shift / r)
    sign = 1 if t >= 0 else -1
    xs = [shift + t * s for s in support]

    def series(ws):
        def entry(j):
            return sum(w * (M + sign * s)**j for s, w in zip(support, ws))
        return sum(abs(t)**j / factorial(j) * entry(j) for j in range(m))

    p = series(weights)
    a = series([abs(w) for w in weights])
    require(p == sum(w * poly(x, m) for x, w in zip(xs, weights)))
    lo, hi = Q(0), Q(0)
    for x, w in zip(xs, weights):
        q = poly(x, m)
        l, u = exp_bounds(x, m + 20)
        require(q <= l <= u <= (1 + r) * q)
        lo += min(w * l, w * u)
        hi += max(w * l, w * u)
    require(p - r * a <= lo <= hi <= p + r * a)
    return p, p - r * a, lo, hi


def complex_word():
    """Check all four directions. Only the imaginary part spoils the small box."""
    sites = (Q(-1), Q(1))
    vacuum = (Q(3), Q(1))
    real, imag = (Q(-7), Q(1)), (Q(9), Q(-1))
    neg = lambda row: tuple(-x for x in row)
    for radius, expected in [(Q(1, 10), [1, 1, -1, 1]), (Q(1, 4), [1, 1, 1, 1])]:
        for row, sign in zip([real, neg(real), neg(imag), imag], expected):
            shifted = [radius * z + w for z, w in zip(vacuum, row)]
            _, lower, lo, hi = test(Q(1), Q(1), Q(1, 64), sites, shifted)
            if sign == 1:
                require(0 < lower <= lo)
            else:
                require(lower <= lo <= hi < 0)


def changing_order():
    """The alternating mesh samples of §4 of period-words.md."""
    for m in range(9):
        i = m + 2
        for n in (32, 64, 128):
            delta = sum((-1)**(i-j) * comb(i, j) * Q((-1)**j, n**m)
                        for j in range(i + 1))
            require(abs(delta) * n**(i-1) == 2**i * n)


def main():
    count = 0
    for M in map(Q, [0, 1, 4]):
        support = (-M, -M / 3, Q(0), M / 2, M)
        for t in (Q(-5, 4), Q(-1, 9), Q(0), Q(2, 3), Q(3, 2)):
            for r in (Q(1), Q(1, 2), Q(1, 7)):
                z, _, lo, hi = test(M, t, r, support, (1, 1, 0, 3, 5))
                require(z > 0 and z <= lo and hi <= (1 + r) * z)
                test(M, t, r, support, (-7, 2, -3, 8, -5))
                count += 1

    # At two sites a positive truncated signed moment need not be safe.
    sites = (Q(-1), Q(1))
    bad, lower, _, upper = test(Q(1), Q(1), Q(1), sites, (Q(36, 5), Q(-1)))
    require(bad == Q(1, 5) and lower < upper < 0)

    # Reverse the cancellation. The sign is right only after refinement.
    pair = (Q(-7), Q(1))
    coarse, lower, lo, _ = test(Q(1), Q(1), Q(1), sites, pair)
    require(lower < coarse == 0 < lo)
    r = Q(1, 64)
    z, _, _, zh = test(Q(1), Q(1), r, sites, (Q(3), Q(1)))
    _, fine, lo, _ = test(Q(1), Q(1), r, sites, pair)
    require(0 < z / 100 < fine < lo and lo > zh / 100)
    print("PASS", count, "rational signed and positive moment checks, both signs of beta")
    print("PASS false positive 1/5 rejected, refined margin 1/100 certified")
    complex_word()
    changing_order()
    print("PASS four complex directions at two radii and 27 changing-order samples")


if __name__ == "__main__":
    main()
