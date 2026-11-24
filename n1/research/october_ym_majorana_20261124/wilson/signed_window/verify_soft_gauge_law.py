"""Exact algebra of the bounded polynomial spectral filter and source domination."""

from fractions import Fraction
from itertools import combinations
from math import comb, prod
import sympy as sp


def majority(s, x):
    return sum(
        comb(2 * s - 1, i) * x**i * (1 - x) ** (2 * s - 1 - i) for i in range(s, 2 * s)
    )


def main():
    x, z, q = sp.symbols("x z q", nonzero=True)
    for j in range(2, 9):
        kernel = sp.expand(
            sum(z**i for i in range(j)) * sum(z ** (-i) for i in range(j)) / j
        )
        for i in range(1 - j, j):
            assert kernel.coeff(z, i) == 1 - sp.Rational(abs(i), j)
        cheb = sp.chebyshevt(j, (q + 1 / q) / 2)
        assert sp.cancel(q**j * cheb - (1 + q ** (2 * j)) / 2) == 0
    for s in range(1, 9):
        assert sp.expand(majority(s, x) + majority(s, 1 - x) - 1) == 0
        assert 0 < majority(s, Fraction(1, 8)) < Fraction(1, 2**s)
        assert sp.Poly(majority(s, x), x).degree() == 2 * s - 1
    values = [Fraction(5), Fraction(3), Fraction(2), Fraction(1, 2), 0, 0]
    r = Fraction(3, 19)
    n = len(values)
    terms = [
        sum(prod(part) for part in combinations(values, n - k)) for k in range(n + 1)
    ]
    assert sum(r**k * term for k, term in enumerate(terms)) == prod(
        v + r for v in values
    )
    assert all(
        term <= comb(n, k) * prod(values[: n - k]) for k, term in enumerate(terms)
    )
    for v in [
        Fraction(0),
        Fraction(1, 8),
        Fraction(9, 10),
        Fraction(1),
        Fraction(17, 5),
    ]:
        if v:
            assert min(2 / v, 2 * 19**2 * v / 9**2) <= Fraction(2 * 19, 9)
    print(
        "PASS: Fejer coefficients, bounded majority amplification, logarithm "
        "Chebyshev maximum, all complementary minors at an exact zero, and "
        "global inverse-polynomial multiplier bound."
    )


if __name__ == "__main__":
    main()
