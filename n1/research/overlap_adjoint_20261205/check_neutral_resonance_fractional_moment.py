"""Exact scalar checks for the full-operator neutral-fiber argument.

These checks do not certify the analytic theorem or a global C14 bound.
Run with: python3 -I -B check_neutral_resonance_fractional_moment.py
"""

from fractions import Fraction
from math import factorial

import sympy as sp


def main():
    checks = 0
    u, x = sp.symbols("u x")
    first = u + x * (1 - u)
    second = u + 2 * x * (1 - u)
    third = u + 3 * x * (1 - u)
    remainder = x**3 * (1 - u)**3 * (2 * u + 3 * x * (1 - u))
    assert sp.expand(first**3 * third - u * second**3 - remainder) == 0
    checks += 1
    assert sp.simplify(first**3 * third / second**3).subs(u, 0) == 3 * x / 8
    checks += 1
    # Eight actual charged free thermal modes contribute a fourth-order zero.
    temporal, N = sp.symbols("temporal N", positive=True)
    squared_free = sp.sin(temporal / (2 * N)) ** 2
    compensated = (first**3 * third / second**3).subs(
        {u: squared_free, x: N**-2}, simultaneous=True
    )
    charged_quotient = (squared_free / compensated) ** 2
    assert sp.limit(charged_quotient / temporal**4, temporal, 0) == sp.Rational(4, 9)
    checks += 1
    assert sp.Rational(4, 9) * factorial(4) == sp.Rational(32, 3)
    checks += 1
    # The perturbed cone lower slope is 1/(4N), retaining all eight factors.
    assert Fraction(1, 4) ** 4 / (Fraction(3, 8) ** 2) == Fraction(1, 36)
    checks += 1
    assert Fraction(1, 36) * factorial(4) == Fraction(2, 3)
    checks += 1
    assert 12 * 16**4 == 786432
    checks += 1
    assert 12 * 30**4 == 9720000
    checks += 1
    assert 786432 + 9720000 * Fraction(4, 3) == 13746432
    checks += 1
    assert 5**3 * 22 * 2**6 == 176000
    checks += 1
    assert 176000 * 13746432 < 2**42
    checks += 1
    assert Fraction(786432 * 14**6 + 12960000, 2) < 2**42
    checks += 1
    assert 128 * 44 * Fraction(1, 2**20) < Fraction(1, 4)
    checks += 1
    # The exponential factors cancel exactly in the selected Cauchy radii.
    assert Fraction(15360, 2**20) < Fraction(1, 4)
    checks += 1
    assert Fraction(12288, 2**60) < Fraction(1, 4)
    checks += 1
    divided_difference = sum(
        (Fraction(1, factorial(j) * factorial(4 - j)) for j in range(5)),
        Fraction(0),
    )
    assert divided_difference == Fraction(2**4, factorial(4))
    checks += 1
    assert 20**4 == 10**4 * 2**4
    checks += 1
    assert Fraction(1, 5) / (Fraction(1, 4) - Fraction(1, 5)) == 4
    checks += 1
    assert Fraction(5, 6) + Fraction(1, 6) == 1
    checks += 1
    assert 1 - 1 / Fraction(6, 5) == Fraction(1, 6)
    checks += 1
    print(f"{checks} exact scalar checks passed; analytic and global scope not certified.")


if __name__ == "__main__":
    main()
