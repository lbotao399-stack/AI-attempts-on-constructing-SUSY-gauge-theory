"""Finite rational checks of the interpolation, calibration and tube reductions."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod


counts = Counter()


def require(name, value):
    if not value:
        raise ArithmeticError(name)
    counts[name] += 1


def dist(x, y):
    return sum((a-b)**2 for a, b in zip(x, y))


def interpolation():
    # Interior points of the actual four-dimensional ball for r = 1/8.
    center = (F(0), F(0), F(0), F(1, 8))
    axes = tuple(tuple(int(i == j) for i in range(4)) for j in range(4))
    points = [center]+[tuple(q+s*F(v, 128) for q, v in zip(center, e))
                       for s in (1, -1) for e in axes]
    require("interior", all(dist(x, center) < F(1, 32)**2 for x in points))

    def h(j, x):
        return prod((dist(x, y)/dist(points[j], y) for y in points[:j]), start=F(1))

    for j, point in enumerate(points):
        require("diagonal", h(j, point) == 1)
        require("zeros", all(h(j, y) == 0 for y in points[:j]))
    # Dynamic interpolation. P_j can be repeated at each later stage.
    for powers in product(range(3), repeat=4):
        def poly(x):
            return prod(a**p for a, p in zip(x, powers))
        alpha = []
        for j, point in enumerate(points):
            def reduced(x):
                return poly(x) - sum(c*h(k, x) for k, c in enumerate(alpha))
            require("earlier values", all(reduced(y) == 0 for y in points[:j]))
            alpha.append(reduced(point))
            require("residual", reduced(point) == 0)
    # Finite positive rational base values, two independent directions per stage.
    # Restrict to the first four points. The fifth pair of signs must be invisible.
    hrows = [[h(j, y) for y in points[:4]] for j in range(5)]
    rrows = [[h(j, y)*(1+y[3]) for y in points[:4]] for j in range(5)]
    sig = tuple(product((-1, 1), repeat=2))
    prices = [F(1, (2**(j+4))*(1+max(map(abs, a))+max(map(abs, b))))
              for j, (a, b) in enumerate(zip(hrows, rrows))]
    seen = {}
    for choices in product(sig, repeat=5):
        w = [F(i+1, 7)*(1+sum(t*(s*h1[i]+u*r1[i]) for (s, u), t, h1, r1 in
                              zip(choices, prices, hrows, rrows))) for i in range(4)]
        total = sum(w)
        normalized = tuple(x/total for x in w)
        require("normalization", min(w) > 0 and sum(normalized) == 1)
        require("invisible tail", seen.setdefault(choices[:4], normalized) == normalized)
    require("nonconstant", len(set(seen.values())) > 4)


def antiatom():
    values = {sum(s*F(1, 4**i) for i, s in enumerate(bits))
              for bits in product((-1, 1), repeat=10)}
    require("distinct signs", len(values) == 2**10)
    for i in range(1, 33):
        require("separated tails", sum(F(1, 4**j) for j in range(i+1, 40))
                < F(1, 3*4**i))
    for j in range(1, 33):
        budget = sum(F(398, 399)*F(1, 2**(k+j)) for k in range(1, 40))
        require("inverse image budget", F(399, 398)*budget < F(1, 2**j))


def tube():
    # Maximal geometric-series loss for the full analytic disk. No sampling in it.
    for n, E, c in product((2, 4, 16, 32, 243, 729), (1, 2, 41, 128, 2**24),
                           (F(1), F(1, 3), F(1, 257))):
        r = c/(1+n)
        small = r/(16*E**3)
        price = 2*E**2*small/(r-small)
        require("determinant margin", F(1, E)-price >= F(3, 4*E))
        require("numerator price", price <= 4*E**2*small/r)
        require("quotient price", price/(F(1, E)-price) <= 8*E**3*small/r)
        require("bare disk", small/4+(small/2)/399 < small/2)
    # The identity T_j((w+w^-1)/2) = (w^j+w^-j)/2 as rational coefficients.
    for w in (F(1), F(2), F(-3, 2), F(5, 3), F(-7, 4)):
        z = (w+1/w)/2
        first, second = F(1), z
        for j in range(1, 97):
            require("cosine continuation", 2*second == w**j+w**(-j))
            first, second = second, 2*z*second-first


if __name__ == "__main__":
    interpolation()
    antiatom()
    tube()
    print("PASS", counts.total(), "rational checks", dict(counts))
