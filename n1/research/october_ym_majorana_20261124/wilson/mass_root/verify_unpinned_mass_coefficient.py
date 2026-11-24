"""Exact 3^4 finite thermal mass coefficient, including all six toron tangent modes."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product


PLANES = list(combinations(range(4), 2))
COS = (2, 1, -1, -2, -1, 1)
SIN = (0, 1, 1, 0, -1, -1)


def symbol(k):
    cc = [COS[j % 6] for j in k]
    ss = [SIN[j % 6] for j in k]
    ww = 8-sum(cc)
    dd = ww*ww+3*sum(v*v for v in ss)
    return cc, ss, ww, dd


def projector(q):
    h = q
    nh = sum(t*t for t in h)
    if not nh:
        return 3, [(p, p, 1) for p in PLANES]
    entries = []
    for mu, nu in PLANES:
        for r, s in PLANES:
            v = (h[mu]*h[r]*(nu == s) - h[mu]*h[s]*(nu == r)
                 - h[nu]*h[r]*(mu == s) + h[nu]*h[s]*(mu == r))
            if v:
                entries.append(((mu, nu), (r, s), v))
    assert sum(v for p, r, v in entries if p == r) == 3*nh
    return nh, entries


def coefficient():
    totals = Counter()
    b = F(0)
    for h in product(range(-1, 2), repeat=4):
        k = tuple(2*x + int(i == 0) for i, x in enumerate(h))
        _, sk, _, dk = symbol(k)
        b += F(3*sum(v*v for v in sk), dk)
        for q in product(range(-1, 2), repeat=4):
            c, s, _, _ = symbol([a + t for a, t in zip(k, q)])  # k + q/2
            _, bk, wk, dl = symbol([a + 2*t for a, t in zip(k, q)])
            prden, entries = projector(q)
            isum = 0
            for (mu, nu), (rho, sig), value in entries:
                t = -wk*c[rho]*c[sig]*int((mu, nu) == (rho, sig))
                t += 3*c[rho]*s[sig]*(bk[nu]*(mu == rho)-bk[mu]*(nu == rho))
                t -= 3*c[sig]*s[rho]*(bk[nu]*(mu == sig)-bk[mu]*(nu == sig))
                isum += value*c[mu]*c[nu]*t
            totals[(any(q), prden*dk*dl)] += isum
    def subtotal(nonzero):
        return sum(F(value, den) for (q, den), value in totals.items() if q == nonzero)/(81*b)
    return b, subtotal(True), subtotal(False)


if __name__ == "__main__":
    den, nonzero, harmonic = coefficient()
    assert den == F(1594005804, 136929793)
    assert nonzero == -F(9508923146618939, 48503752173893016)
    assert harmonic == -F(574322830011587, 158739552569104416)
    assert nonzero + harmonic == -F(26818368031416097, 134318082943088352)
    print("Spin/color-reduced denominator:", den)
    print("Nonzero momentum coefficient:", nonzero)
    print("Harmonic coefficient:", harmonic)
    print("Full signed root coefficient:", nonzero + harmonic)
    print("Negative coefficient:", nonzero + harmonic < 0)
