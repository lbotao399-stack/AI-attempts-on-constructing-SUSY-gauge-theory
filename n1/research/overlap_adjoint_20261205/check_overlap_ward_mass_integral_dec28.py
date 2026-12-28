"""Issue 305. Li Botao, operator. OpenAI Codex GPT-6 /root.

Rational integration after the pointwise proof in the companion symbol
checker. See overlap_ward_mass_symbol_dec28.md for the inequalities.
"""

from fractions import Fraction as Q
from itertools import combinations
from math import factorial, isqrt, prod
from pathlib import Path
import runpy

n = 64
u = 1 << 112
v = 1 << 64


def check(statement):
    if not statement:
        raise ArithmeticError("failed certificate")


def pi_interval():
    # Alternating bounds at 1/5 and 1/239.
    def atan(q):
        partial = sum(Q((-1) ** k, (2 * k + 1) * q ** (2 * k + 1)) for k in range(64))
        return partial, partial + Q(1, 129 * q**129)

    a, b = atan(5)
    c, d = atan(239)
    return 16 * a - 4 * d, 16 * b - 4 * c


def coordinates():
    # Exact endpoint enclosures at multiples of pi/n.
    scale = 1 << 192
    co = [(scale, scale), (0, 0), (-scale, -scale)]
    while len(co) < n + 1:
        old = co
        side = len(old) - 1
        co = [None] * (2 * side + 1)
        for j, (x, y) in enumerate(old):
            if j == side:
                co[j] = (0, 0)
            else:
                a = isqrt((scale + x) * scale // 2)
                b = isqrt((scale + y) * scale // 2) + 1
                co[j] = (a, b)
                co[2 * side - j] = (-b, -a)
    cosine = [(Q(x, scale), Q(y, scale)) for x, y in co]
    sine = [cosine[abs(n // 2 - j)] for j in range(n + 1)]
    # Pin the two endpoints and the exact midpoint.
    sine[0] = sine[-1] = (Q(0), Q(0))
    sine[n // 2] = (Q(1), Q(1))
    a = [(max(0, 1 - y), min(2, 1 - x)) for x, y in cosine]
    a[0] = (Q(0), Q(0))
    a[-1] = (Q(2), Q(2))
    return a, sine


def inputs():
    x, s = coordinates()
    pi0, pi1 = pi_interval()
    moments = []
    for i in range(n):
        lower = upper = Q(1)
        row = [u]
        for k in range(1, 6):

            def boundary(j, side):
                return x[j][side] ** (k - 1) * s[j][side]

            # k times the mean of a^k from the derivative of sin(t) a^(k-1).
            b0 = n * (boundary(i + 1, 0) - boundary(i, 1))
            b1 = n * (boundary(i + 1, 1) - boundary(i, 0))
            lower = ((2 * k - 1) * lower - max(b1 / pi0, b1 / pi1)) / k
            upper = ((2 * k - 1) * upper - min(b0 / pi0, b0 / pi1)) / k
            j = max(0, (lower * u) // 1)
            check(0 <= j <= 2**k * u and lower <= upper and upper * u <= j + 2)
            row.append(j)
        moments.append(row)
    return moments, [int(lo * v) for lo, _ in x], [-int(-hi * v // 1) for _, hi in x]


def coefficients():
    module = runpy.run_path(
        str(Path(__file__).with_name("check_overlap_ward_mass_symbol_dec28.py"))
    )
    p, b = module["weights"]()
    data = []
    for g in (p, b):
        for factor in (1, module["A"], module["W"]):
            t = module["integer_terms"](g * factor)
            # Worst error by telescoping four products of approximate moments.
            check(8 * v * sum(abs(c) * 2 ** sum(k) for k, c in t.items()) < u)
            check(max(max(k) for k in t) <= 5)
            data.append(
                [
                    t.get((i, j, k, last), 0)
                    for i in range(6)
                    for j in range(6)
                    for k in range(6)
                    for last in range(6)
                ]
            )
    return data


def contract(t, m):
    # Six terms, one polynomial coordinate. Keep denominator u^4 to the end.
    a, b, c, d, e, f = m
    return [
        a * t[j]
        + b * t[j + 1]
        + c * t[j + 2]
        + d * t[j + 3]
        + e * t[j + 4]
        + f * t[j + 5]
        for j in range(0, len(t), 6)
    ]


def corners(endpoints, upper):
    A = sum(endpoints)
    W = 2 * sum(x * y for x, y in combinations(endpoints, 2))
    return A, v + ((W + v - 1) // v if upper else W // v)


def estimate(a0, w0, a1, w1, means, exponent):
    def reciprocal(x, w, upper):
        # Increasing sqrt for the lower bound, decreasing for the upper.
        e = isqrt(w * v) + int(not upper)
        den = e**exponent * (v + e) ** 2 * x * (x + e - v)
        check(den > 0 and w >= v and x > 0)
        return (v ** (5 + exponent)) // den + int(upper)

    m, ma, mw = means
    # Each integer reduced mean z encloses the true scaled one in [z-1,z+2].
    low = max(0, m - 1)
    high = m + 2
    check(0 < high and 0 < a0 < a1 and v <= w0 < w1)
    if low:
        ax = (ma + 2) * v // low + 1
        wx = (mw + 2) * v // low + 1
        lower = low * reciprocal(ax, wx, False) * v
    else:
        lower = 0

    def fraction(y, t0, t1):
        q = (y - 1) * v // high
        return max(0, min(v, (q - t0) * v // (t1 - t0)))

    sa = fraction(ma, a0, a1)
    sw = fraction(mw, w0, w1)
    upper = high * (
        (v - max(sa, sw)) * reciprocal(a0, w0, True)
        + max(0, sa - sw) * reciprocal(a1, w0, True)
        + max(0, sw - sa) * reciprocal(a0, w1, True)
        + min(sa, sw) * reciprocal(a1, w1, True)
    )
    check(0 <= lower <= upper)
    return lower, upper


def main():
    mom, x0, x1 = inputs()
    data = coefficients()
    lower = upper = points = orbits = 0
    for i in range(n):
        ti = [contract(t, mom[i]) for t in data]
        for j in range(i, n):
            tj = [contract(t, mom[j]) for t in ti]
            for k in range(j, n):
                tk = [contract(t, mom[k]) for t in tj]
                for last in range(k, n):
                    indices = (i, j, k, last)
                    ways = 24 // prod(factorial(indices.count(r)) for r in set(indices))
                    orbits += 1
                    points += ways
                    if last == 0:
                        upper += 12 * v**3
                        continue
                    a0, w0 = corners([x0[r] for r in indices], False)
                    a1, w1 = corners([x1[r + 1] for r in indices], True)
                    means = [contract(t, mom[last])[0] * v // (u**4) for t in tk]
                    for start, exponent in ((0, 2), (3, 1)):
                        lo, hi = estimate(
                            a0, w0, a1, w1, means[start : start + 3], exponent
                        )
                        lower += ways * lo
                        upper += ways * hi
    den = v**3 * n**4
    low = lower * 10**6 // den
    high = -(-upper * 10**6 // den)
    check(points == n**4 and orbits == n * (n + 1) * (n + 2) * (n + 3) // 24)
    print(
        "permutation orbits", orbits, "boxes", points, "enclosure", low, high, "/10^6"
    )
    check(357016 <= low <= high <= 363305)


if __name__ == "__main__":
    main()
