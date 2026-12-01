"""Exact finite checks for the smooth-spectator normalization identity.

These checks certify algebraic identities, not a cutoff-uniform partition
ratio. The analytic scope is in smooth_spectator_normalization.md.
"""

import json
from fractions import Fraction

import sympy as sp


def main():
    y = sp.symbols("y", nonnegative=True)
    epsilon = sp.symbols("epsilon", positive=True)
    f = y - y**2 / sp.sqrt(1 + y**2)
    derivative = 1 - y * (y**2 + 2) / (1 + y**2) ** sp.Rational(3, 2)
    assert sp.simplify(sp.diff(f, y) - derivative) == 0
    assert sp.expand((1 + y**2)**3 - y**2 * (y**2 + 2)**2) == 1 - y**2 - y**4

    turning_squared = (sp.sqrt(5) - 1) / 2
    assert sp.simplify(turning_squared**2 + turning_squared - 1) == 0
    assert turning_squared.is_positive
    assert sp.simplify(1 - turning_squared - turning_squared**2) == 0
    # This identity establishes y/sqrt(1+y^2)=turning_squared:
    # both sides are positive, so equality of their squares suffices.
    assert sp.simplify(turning_squared / (1 + turning_squared)
                       - turning_squared**2) == 0
    assert sp.simplify((1 - turning_squared)**2 * turning_squared
                       - turning_squared**5) == 0
    assert sp.simplify((turning_squared + 1)**3
                       - turning_squared * (turning_squared + 2)**2) == 0

    # Rational controls use a Pythagorean parameterization so every
    # square root and all regularized-spectator quantities are exact.
    controls = 0
    for denominator in range(1, 25):
        for numerator in range(-denominator + 1, denominator):
            u = Fraction(numerator, denominator)
            x = 2 * u / (1 - u * u)
            root = (1 + u * u) / (1 - u * u)
            assert root * root == 1 + x * x
            spectator = x / root
            assert abs(spectator) <= 1
            assert 0 <= abs(x) - spectator * x <= Fraction(1, 2)
            assert abs(x) - spectator * x == abs(x) / (root * (root + abs(x)))
            controls += 1

    print(json.dumps({
        "status": "passed",
        "exact_symbolic_identities": 7,
        "rational_controls": controls,
        "sharp_error_constant": "((sqrt(5)-1)/2)^(5/2)",
        "claims_excluded": [
            "uniform signed partition ratio",
            "continuum limit",
            "milestone completion"
        ]
    }, sort_keys=True))


if __name__ == "__main__":
    main()
