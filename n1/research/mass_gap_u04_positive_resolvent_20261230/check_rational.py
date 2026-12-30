"""Exact checks of the scalar constants, physical interpolation and tree.

All comparisons use integers or fractions, including the outward bounds
on exponentials. The synthetic finite laws are algebraic diagnostics.
They do not sample the interacting gauge law.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import prod
from random import Random

stats = Counter()


def test(tag, assertion):
    if not assertion:
        raise AssertionError(tag)
    stats[tag] += 1


@lru_cache(None)
def exp_bounds(x):
    """Rational Taylor sum with a geometric majorant on the positive tail."""
    if x < 0:
        lo, hi = exp_bounds(-x)
        return 1 / hi, 1 / lo
    if x == 0:
        return F(1), F(1)
    r = F(x)
    halves = 0
    while r > 1:
        r /= 2
        halves += 1
    term = total = F(1)
    for i in range(1, 33):
        term *= r / i
        total += term
    # The first omitted term has order 33. Subsequent ratios are <= r/34.
    hi = total + (term*r/33)/(1-r/34)
    return total ** (2**halves), hi ** (2**halves)


def series(n, y):
    return sum((y**i/i for i in range(1, n+1)), F(0))


def scalar():
    tests = sorted({F(i, b) for b in [4, 5, 8, 9, 11, 17, 19, 23] for i in range(b+1)})
    for p in [1, 2, 3, 4, 5, 8, 10]:
        n = p - 1
        c, C = exp_bounds(-p*series(n, F(1)))
        for y in tests:
            logweight = -p*series(n, y)
            lo, hi = exp_bounds(logweight)
            test("upper", hi <= (1-y)**p + y**p)
            if y == 1:
                test("zero slot sharp", (lo, hi) == (c, C))
                if p != 1:
                    test("larger constant fails", C < (1+F(1, 10**8))*c)
            else:
                test("lower", (1-y)**p + C*y**p <= lo)
            if y in [0, 1] or p == 1:
                continue
            # Unscaled envelope at a = 1-y, shift = y.
            test("strict interior", (1-y)**p+C*y**p < lo <= hi < (1-y)**p+y**p)
        for a in tests:
            for v in [F(1, 4096), F(1, 100), F(1, 5), F(9, 10), F(63, 64)]:
                u = v/(1-v)
                w = (1-a)*v
                q = u/(a+u)
                y = w/(a+w)
                test("common height", (a+u)/(1+u) == a+w)
                test("mass derivative", y == (1+u)*q-u and 0 <= y <= 1)
                test("unit vanishes", (y == 0) == (a == 1))
                test("bottom split", a**p+(1-a)**p >= F(1, 2)**p)
                # Independent check of the rescaling inequality. Use the
                # worst endpoint of each enclosure, including on the toll.
                lo, hi = exp_bounds(-p*series(n, y))
                test("physical upper", (a+w)**p*hi <= a**p + v**p)
                test("physical lower", a**p+C*(v/2)**p <= (1+c*v**p)*(a+w)**p*lo)


def polynomial(a, b):
    u = [F(0)] * (len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            u[i+j] += x*y
    return u


def measured(rng, size, rank, m, v):
    # One height per quartet, exact total on a finite atomic base.
    # Each row polynomial is evaluated along a + z v (1-a).
    table = []
    for k in range(size):
        heights = ([F(0)]*rank if k == 0 else [F(1)]*rank if k == 1 else
                   [F(rng.randrange(7), 6) for _ in range(rank)])
        base = F(rng.randint(1, 19)) if k != size-1 else F(0)
        h = [x + (1-x)*m*m for x in heights]
        poly = [base]
        for a in h:
            poly = polynomial(poly, [a, (1-a)*v])
        w = sum(poly)
        S = [a + (1-a)*v for a in h]
        Y = sum((1-a)*v/d for a, d in zip(h, S))
        P = sum(v/((1-v)*d) for d in [a+v/(1-v) for a in h])
        test("physical score", Y == (P-rank*v)/(1-v))
        test("total", w == base * prod(S))
        test("derivative", sum(i*x for i, x in enumerate(poly)) == w*Y)
        test("starting law", poly[0] == base*prod(h))
        table.append((poly, w, Y, P))
    return table


def tree():
    rng = Random(3051837)
    for m in [F(0), F(1, 400), F(1, 10), F(1, 2), F(1)]:
        for v in [F(1, 100), F(1, 5), F(4, 5)]:
            for rank in [1, 2, 4, 7]:
                tab = measured(rng, 13, rank, m, v)
                total = sum(x[1] for x in tab)
                root = sum(x[1]*x[2] for x in tab)/total
                for split in [lambda j: j % 3, lambda j: j % 7, lambda j: int(tab[j][3]),
                              lambda j: j]:
                    bins = [j for j in range(14)]
                    mass = drift = upper = lower = F(0)
                    for i in bins:
                        group = [r for j, r in enumerate(tab) if split(j) == i]
                        w = sum((r[1] for r in group), F(0))
                        if not w:
                            test("null children", all(not any(r[0]) for r in group))
                            continue
                        dy = sum(r[1]*r[2] for r in group)
                        d = dy/w-root
                        mass += w
                        drift += w*d
                        q = list(map(sum, zip(*(r[0] for r in group))))
                        slope = sum(i*x for i, x in enumerate(q))
                        test("log branch", d == (slope*total-w*total*root)/(w*total))
                        if not d:
                            lower += w
                            upper += w
                            continue
                        lo, hi = exp_bounds(-d)
                        test("price positive", lo-1+d >= 0)
                        test("quadratic cap", hi-1+d <= exp_bounds(max(F(0), -d))[0]*d*d/2)
                        if d > 0:
                            test("linear cap", hi-1+d <= d)
                        upper += w*hi
                        lower += w*lo
                    test("partition mass", mass == total)
                    test("zero drift", drift == 0)
                    test("Jensen lower enclosure", upper >= lower >= total)


def hidden():
    # M independent neutral quartets can randomly have four zero slots.
    # R is a scale parameter. The massless-to-shifted log partition has
    # compensated remainder at most 1/(2R^4), but the centered price diverges.
    for R in range(3, 28):
        K, M = 2**R, 2**(4*R)
        u = F(1, (R*K)**2)
        p = u/(1+u)
        test("compensated bound", M*u**2/2 == F(1, 2*R**4))
        test("tilted probability", 0 < p <= F(1, 2))
        test("variation lower", M*p/4 >= F(K**2, 8*R**2))
        test("single-slot lower", exp_bounds(-1)[0] > F(1, 3))
        # log(1-z) >= -z/(1-z), z = (1-e^-1)p <= (2/3)p
        test("log deficit lower", p-(2*p/3)/(1-2*p/3) >= p/4)


if __name__ == "__main__":
    scalar()
    tree()
    hidden()
    print("PASS", sum(stats.values()), "rational comparisons")
    print(dict(sorted(stats.items())))
