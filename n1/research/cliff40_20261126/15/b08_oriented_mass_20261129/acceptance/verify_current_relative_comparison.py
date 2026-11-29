#!/usr/bin/env python3
"""Read-only exact arithmetic checks for the current-relative budget.

No Wilson integral, mixed center, determinant or tuned mass is evaluated.
The analytic temporal-reduction proof is a separate dependency.
"""
from fractions import Fraction
import json

import sympy as sp


def check_source_constants():
    assert 4 * 12 * 12 * 2 == 1152
    assert 4 * 12 * 12 == 576
    assert 1152 * 2592 == 2985984
    assert Fraction(3, 2) + 3 == Fraction(9, 2)
    assert 2 * 12 == 24


def check_support_offsets():
    period = sp.symbols("period", integer=True, positive=True)
    separation = period / 3
    assert sp.expand(period - separation - 2 * period / 3) == 0
    for offset in (0, 1, 3, 6):
        assert sp.expand(period - separation - offset
                         - (2 * period / 3 - offset)) == 0
    # All admitted periods have N = 36 + 3k, k >= 0; both parities remain.
    nonnegative_integer = sp.symbols("nonnegative_integer", integer=True,
                                    nonnegative=True)
    for offset in (0, 1, 3, 6):
        onset = 2 * (36 + 3 * nonnegative_integer) / 3 - offset
        assert onset.is_positive is True


def check_exponent_and_all_periods():
    period = sp.symbols("period", positive=True)
    assert Fraction(2240) - Fraction(6800, 36) == Fraction(18460, 9)
    assert Fraction(2, 3 * 2592) == Fraction(1, 3888)
    assert sp.expand(
        sp.Rational(18460, 9) * period**4 - period / 3888
        - 2051 * period**4 - period * (432 * period**3 - 1) / 3888
    ) == 0

    nonnegative_integer = sp.symbols("nonnegative_integer", integer=True,
                                    nonnegative=True)
    admitted_period = 36 + 3 * nonnegative_integer
    coefficients = sp.Poly(
        sp.expand(admitted_period * (432 * admitted_period**3 - 1)),
        nonnegative_integer,
    ).all_coeffs()
    assert all(coefficient > 0 for coefficient in coefficients)
    assert sp.factor(
        2240 - 6800 / admitted_period - sp.Rational(18460, 9)
        - 1700 * nonnegative_integer / (9 * (nonnegative_integer + 12))
    ) == 0

    # log(1+m) <= m follows by integrating the nonnegative derivative
    # of m - log(1+m); this uses no floating point logarithm.
    mass = sp.symbols("mass", positive=True)
    assert sp.simplify(sp.diff(mass - sp.log(1 + mass), mass)
                       - mass / (1 + mass)) == 0
    assert (mass / (1 + mass)).is_positive is True


def main():
    checks = (
        ("complete current row and normalization constants", check_source_constants),
        ("original and coarse fermion support offsets", check_support_offsets),
        ("exact exponent lower bound for every admitted period", check_exponent_and_all_periods),
    )
    for _, check in checks:
        check()
    print(json.dumps({
        "status": "PASS",
        "reviewer": "/root/oriented_acceptance_35",
        "input_commit": "c8b274878f901690f7f3a9e6861bcdaba3c1fdf3",
        "exact_arithmetic_group_count": len(checks),
        "exact_arithmetic_groups": [label for label, _ in checks],
        "physical_integrals_evaluated": 0,
        "signed_centers_certified": 0,
        "determinant_exclusions_certified": 0,
        "tuned_families_constructed": 0,
        "completion_credit_claimed": 0,
        "scope": "Lower bound on the computed upper error budget, not on the actual error.",
    }, indent=2))


if __name__ == "__main__":
    main()
