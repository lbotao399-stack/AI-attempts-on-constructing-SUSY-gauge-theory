"""Exact finite checks for the compact covariance and quantitative refinement bound."""

from collections import Counter
from fractions import Fraction
from itertools import product
import sympy as sp


def stencil(periods):
    sites = list(product(*map(range, periods)))

    def step(x, mu):
        y = list(x)
        y[mu] = (y[mu] + 1) % periods[mu]
        return tuple(y)

    def mutable(x, mu):
        return x[mu] % 3 == 2 or any(n % 3 for n in x[mu + 1 :])

    column = Counter()
    row = Counter()
    for x in sites:
        root = tuple(n // 3 for n in x)
        for mu in range(4):
            y = x
            for _ in range(3):
                if mutable(y, mu):
                    column[(y, mu)] += 1
                    row[(root, mu)] += 1
                y = step(y, mu)
    assert set(column.values()) == {3}
    assert max(row.values()) <= 243
    assert Fraction(max(column.values()) * max(row.values()), 81**2) <= Fraction(1, 9)


def main():
    for periods in [(3, 3, 3, 3), (3, 6, 9, 3), (6, 6, 6, 6)]:
        stencil(periods)
    a, b, c, d, e, f = sp.symbols("a b c d e f", real=True)
    x = sp.Matrix([[a, b, c], [d, e, f]])
    cross = lambda a, b, c: sp.Matrix([[0, -c, b], [c, 0, -a], [-b, a, 0]])
    stack = cross(a, b, c).col_join(cross(d, e, f))
    assert (stack.T * stack - (x * x.T).trace() * sp.eye(3) + x.T * x).applyfunc(
        sp.expand
    ) == sp.zeros(3)
    t = sp.symbols("t")
    h = sp.Matrix([[2, 3], [-1, 4]])
    r = sp.Matrix([[1, 0], [2, 0]])
    g0 = h.inv()
    g = (h + t * r).inv()
    residual = (
        g
        - g0
        + t * g0 * r * g0
        - t**2 * g0 * r * g0 * r * g0
        + t**3 * g0 * r * g0 * r * g0 * r * g
    )
    assert residual.applyfunc(sp.cancel) == sp.zeros(2)
    n = Fraction(3, 2)
    beta_second = n**2 / ((n + n) * (n + n + 1))
    angular = Fraction(2, 3)
    assert 6 * beta_second * angular == Fraction(3, 4)
    lower = 1 / Fraction(16) / Fraction(217, 9) * Fraction(3, 4)
    assert lower == Fraction(27, 13888) > Fraction(1, 110592)
    print(
        "PASS: forest averaging columns, two-curl Gram identity, "
        "finite resolvent remainder, Gaussian radial moment, explicit wedge separation."
    )


if __name__ == "__main__":
    main()
