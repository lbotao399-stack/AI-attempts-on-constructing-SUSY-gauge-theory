#!/usr/bin/env python3
"""Exact finite checks; no physical integral or asymptotic theorem is simulated."""

import json
from fractions import Fraction

import sympy as sp


def cutoff_and_constants():
    assert Fraction(4992, 4 * 156) == Fraction(8)
    power = Fraction(1)
    lower = power
    for degree in range(1, 81):
        power *= Fraction(8, degree)
        lower += power
    upper = lower + power * Fraction(8, 81) / (1 - Fraction(8, 82))
    assert Fraction(2980) < lower < upper < Fraction(2981)
    assert 2979 < 2980 < 2981 < 2982 and 2982 % 3 == 0
    assert 3 * 1248 == 3744
    assert Fraction(3744, 25) * Fraction(2592, 2591) == Fraction(9704448, 64775)
    assert Fraction(3744, 25) * Fraction(2592, 2593) == Fraction(9704448, 64825)
    assert (Fraction(2593, 2592) - Fraction(2592, 2593)) / 2 == Fraction(5185, 13442112)
    return {
        "first_admitted_strict_improvement": 2982,
        "exponential_certified_integer_enclosure": [2980, 2981],
        "whole_cap_constant": "9704448/64775",
        "positive_endpoint_constant": "9704448/64825",
        "positive_endpoint_hyperbolic_sine": "5185/13442112",
    }


def complete_gram_identity():
    c1, c2, G_plus, derivative_c1 = sp.symbols("c1 c2 G_plus derivative_c1", real=True)
    t = sp.symbols("t", positive=True)
    wronskian = c1 * derivative_c1 + c2 * G_plus
    full_squared_column = (
        (c2**2 + c1**2) * G_plus
        + 2 * c1 * c2 * derivative_c1
        + 2 * c1**2 * c2 / t
    )
    thermal_gram_determinant = G_plus**2 + 2 * c2 * G_plus / t - derivative_c1**2
    assert sp.expand(
        G_plus * full_squared_column - wronskian**2
        - c1**2 * thermal_gram_determinant
    ) == 0
    return {"full_current_identity": "exact", "all_cross_terms_retained": True}


if __name__ == "__main__":
    print(json.dumps({
        "finite_exact_groups_passed": 2,
        "cutoff_and_constants": cutoff_and_constants(),
        "complete_gram_identity": complete_gram_identity(),
        "scope": "Exact finite identities; actual frequency theorem is a cited analytic input.",
        "physical_haar_integral_evaluated": False,
        "endpoint_sign_proved": False,
        "admissible_mass_sequence_proved": False,
    }, indent=2, sort_keys=True))
