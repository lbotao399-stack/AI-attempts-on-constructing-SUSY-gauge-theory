#!/usr/bin/env python3
"""Exact complete polynomial checks for the tilted SU(2) derivative bound.

The analytic proof covers every degree and every nonnegative staple.
The finite checks retain all radial blocks and angular multiplicities at
degrees 13 and 16, at staples 1 and 87. Positive Bessel series with rational
tails bound the actual exponential weight; no truncated weight is substituted.
No physical current or interacting Haar integral is evaluated.
"""
from fractions import Fraction
from math import comb
import json
import sympy as sp

BITS = 768
UNIT = 1 << BITS
TERMS = 256


def interval(value_low, value_high):
    low = value_low.numerator * UNIT // value_low.denominator
    high = -((-value_high.numerator * UNIT) // value_high.denominator)
    assert low <= high
    return low, high


def add(left, right):
    return left[0] + right[0], left[1] + right[1]


def scale(value, coefficient):
    if coefficient >= 0:
        return value[0] * coefficient, value[1] * coefficient
    return value[1] * coefficient, value[0] * coefficient


def divide(value, denominator):
    assert denominator > 0
    return value[0] // denominator, -((-value[1]) // denominator)


def first_moment(l, staple, odd):
    # Base radial measure normalized to mass one at staple zero.
    term = Fraction(staple, 2 * (l + 2)) if odd else Fraction(1)
    total = term
    for k in range(TERMS):
        term *= Fraction(staple * staple, 4 * (k + 1) * (k + l + 3 if odd else k + l + 2))
        total += term
    # The first omitted term has k=TERMS in the ratio convention above.
    next_term = term * Fraction(staple * staple, 4 * (TERMS + 1) * (TERMS + l + 3 if odd else TERMS + l + 2))
    following_ratio = Fraction(staple * staple, 4 * (TERMS + 2) * (TERMS + l + 4 if odd else TERMS + l + 3))
    assert following_ratio < 1
    upper = total + next_term / (1 - following_ratio)
    return interval(total, upper)


def moments(l, staple, highest):
    values = [first_moment(l, staple, False), first_moment(l, staple, True)]
    for j in range(highest - 1):
        numerator = add(scale(values[j], staple), scale(values[j + 1], -(j + 2 * l + 3)))
        if j:
            numerator = add(numerator, scale(values[j - 1], j))
        values.append(divide(numerator, staple))
    assert len(values) == highest + 1
    return values


def positive_definite_integer(matrix):
    """Bareiss pivots are consecutive leading principal determinants."""
    a = [row[:] for row in matrix]
    previous = 1
    for k in range(len(a)):
        pivot = a[k][k]
        assert pivot > 0, (k, pivot)
        if k == len(a) - 1:
            return
        for i in range(k + 1, len(a)):
            for j in range(k + 1, len(a)):
                numerator = a[i][j] * pivot - a[i][k] * a[k][j]
                quotient, remainder = divmod(numerator, previous)
                assert remainder == 0
                a[i][j] = quotient
        for i in range(k + 1, len(a)):
            a[i][k] = 0
        previous = pivot


def complete_weighted_block(degree, l, staple):
    n = degree - l
    values = moments(l, staple, 2 * n + 1)
    constant = degree * (degree + 2) + 4 * degree * staple
    bounds = []
    for i in range(n + 1):
        row = []
        for j in range(n + 1):
            value = scale(values[i + j], constant - l * (l + 2) + i * j)
            if i * j:
                value = add(value, scale(values[i + j - 2], -i * j))
            value = add(value, scale(values[i + j + 1], -l * staple))
            row.append(value)
        bounds.append(row)
    midpoint = [[(lo + hi) // 2 for lo, hi in row] for row in bounds]
    error = max(max(midpoint[i][j] - bounds[i][j][0], bounds[i][j][1] - midpoint[i][j])
                for i in range(n + 1) for j in range(n + 1))
    # For the true symmetric matrix, ||error|| <= (n+1)*max entry error.
    lower = [[midpoint[i][j] - ((n + 1) * error if i == j else 0)
              for j in range(n + 1)] for i in range(n + 1)]
    assert lower == [list(row) for row in zip(*lower)]
    positive_definite_integer(lower)
    return {"angular_degree": l, "radial_dimension": n + 1,
            "angular_multiplicity": 2 * l + 1}


def complete_unweighted_and_generators():
    q = sp.symbols("q0:4", real=True)
    columns = []
    for a in range(1, 4):
        values = [q[a] / 2]
        for c in range(1, 4):
            values.append((-q[0] * int(a == c) +
                           sum(sp.LeviCivita(a, b, c) * q[b] for b in range(1, 4))) / 2)
        columns.append(sp.Matrix(values))
    generators = sp.Matrix.hstack(*columns)
    gram = 4 * generators * generators.T
    target = sum(x * x for x in q) * sp.eye(4) - sp.Matrix(q) * sp.Matrix(q).T
    assert all(sp.expand(x) == 0 for x in gram - target)
    x = sp.symbols("x", real=True)
    totals = {}
    for degree in (13, 16):
        dimension = 0
        for l in range(degree + 1):
            for k in range(degree - l + 1):
                radial = sp.gegenbauer(k, l + 1, x)
                expression = (-(1 - x*x) * sp.diff(radial, x, 2) +
                              (2*l + 3) * x * sp.diff(radial, x) +
                              l*(l+2)*radial -
                              (l+k)*(l+k+2)*radial)
                assert sp.expand(expression) == 0
                dimension += 2*l + 1
        assert dimension == sum((k + 1)**2 for k in range(degree + 1))
        assert dimension == comb(degree+4, 4) - comb(degree+2, 4)
        totals[str(degree)] = dimension
    return totals


def main():
    dimensions = complete_unweighted_and_generators()
    cases = []
    for degree in (13, 16):
        for staple in (1, 87):
            blocks = [complete_weighted_block(degree, l, staple) for l in range(degree + 1)]
            assert sum(b["radial_dimension"] * b["angular_multiplicity"] for b in blocks) == dimensions[str(degree)]
            cases.append({"degree": degree, "staple": staple, "blocks": len(blocks),
                          "complete_scalar_dimension": dimensions[str(degree)],
                          "strict_rational_matrix_certificate": True})
    values = moments(0, 87, 2)
    # p=q1: the tilted derivative energy exceeds the unweighted 3/4 bound.
    invalid_constant_defect = add(scale(values[2], 4), scale(values[0], -1))
    assert invalid_constant_defect[0] > 0
    constants = {str(d): {"constant": str(Fraction(d*(d+2), 4)), "beta_coefficient": 6*d}
                 for d in (13, 16, 26, 32)}
    print(json.dumps({
        "status": "pass", "exact_groups": 2,
        "complete_unweighted_dimensions": dimensions,
        "weighted_full_space_cases": cases,
        "moment_interval_bits": BITS, "positive_series_terms": TERMS + 1,
        "all_angular_multiplicities_retained": True,
        "original_generator_normalization": "minus_i_sigma_over_2",
        "unweighted_constant_shortcut": "rejected_by_complete_q1_witness",
        "explicit_constants": constants,
        "physical_haar_integral_evaluated": False,
        "physical_current_gram_identification_proved": False,
        "physical_endpoint_sign_proved": False
    }, sort_keys=True))


if __name__ == "__main__":
    main()
