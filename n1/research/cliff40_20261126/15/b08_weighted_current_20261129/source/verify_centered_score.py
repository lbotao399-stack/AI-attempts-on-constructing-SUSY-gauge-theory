#!/usr/bin/env python3
"""Exact rational checks supporting the all-mode centered-score proof.

The positive Bessel series is enclosed by its complete geometric tail.
Logarithms are enclosed by the positive atanh series after exact dyadic
range reduction. These finite cases are checks, not the all-mode proof.
No physical gauge/Fock space or interacting integral is evaluated.
"""

from fractions import Fraction
from functools import lru_cache
from math import factorial
import json


@lru_cache(maxsize=None)
def bessel_interval(order, beta):
    term = (beta / 2) ** order / factorial(order)
    total = term
    index = 0
    while True:
        next_term = term * (beta / 2) ** 2 / (
            (index + 1) * (index + order + 1)
        )
        subsequent_ratio = (beta / 2) ** 2 / (
            (index + 2) * (index + order + 2)
        )
        if subsequent_ratio < 1:
            upper = total + next_term / (1 - subsequent_ratio)
            if upper - total < total / 10**36:
                return total, upper
        total += next_term
        term = next_term
        index += 1
        assert index < 10000


def logarithm_series_interval(value):
    assert 1 <= value <= 2
    argument = (value - 1) / (value + 1)
    power = argument
    total = Fraction(0)
    for index in range(60):
        total += power / (2 * index + 1)
        power *= argument * argument
    remainder = power / (121 * (1 - argument * argument))
    return 2 * total, 2 * (total + remainder)


LOGARITHM_TWO = logarithm_series_interval(Fraction(2))


def logarithm_interval(value):
    assert value > 0
    if value < 1:
        lower, upper = logarithm_interval(1 / value)
        return -upper, -lower
    exponent = 0
    while value >= 2:
        value /= 2
        exponent += 1
    dyadic_scale = 2**128
    floor_numerator = value.numerator * dyadic_scale // value.denominator
    lower_value = Fraction(floor_numerator, dyadic_scale)
    upper_value = Fraction(floor_numerator + 1, dyadic_scale)
    lower = logarithm_series_interval(lower_value)[0]
    upper = logarithm_series_interval(upper_value)[1]
    return (
        lower + exponent * LOGARITHM_TWO[0],
        upper + exponent * LOGARITHM_TWO[1],
    )


def verify_score_case(beta, original_representation_label):
    first = bessel_interval(1, beta)
    second = bessel_interval(2, beta)
    current = bessel_interval(original_representation_label + 1, beta)
    adjacent = bessel_interval(original_representation_label + 2, beta)
    score_lower = (
        original_representation_label / beta
        + adjacent[0] / current[1]
        - second[1] / first[0]
    )
    score_upper = (
        original_representation_label / beta
        + adjacent[1] / current[0]
        - second[0] / first[1]
    )
    kinetic_logarithm_lower = logarithm_interval(first[0] / current[1])[0]
    assert score_lower > 0
    assert beta * score_upper * LOGARITHM_TWO[1] < kinetic_logarithm_lower


def main():
    cases = (
        (Fraction(1, 2), 1),
        (Fraction(4), 1),
        (Fraction(4), 8),
        (Fraction(16), 1),
        (Fraction(16), 16),
        (Fraction(32), 64),
    )
    for beta, original_representation_label in cases:
        verify_score_case(beta, original_representation_label)
    print(json.dumps({
        "mathematical_check_groups": 1,
        "exact_rational_interval_cases": len(cases),
        "strict_interval_inequalities": 2 * len(cases),
        "status": "passed",
        "all_mode_proof": "sharper_centered_score_form.md, equations (2)-(14)",
        "interacting_integral_executed": False,
    }, sort_keys=True))


if __name__ == "__main__":
    main()
