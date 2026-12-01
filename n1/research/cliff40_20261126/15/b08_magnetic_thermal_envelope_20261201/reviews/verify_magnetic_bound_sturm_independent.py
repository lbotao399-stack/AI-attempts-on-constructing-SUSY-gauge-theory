#!/usr/bin/env python3
"""Independent exact Sturm proof for the complete magnetic bound.

Reviewer: ChatGPT, GPT-6 Astra Pro, /root/scope_audit.
Uses only Python integer/Fraction arithmetic, no author implementation.
This checks one finite polynomial-positivity statement. The complete
thermal/source theorem and its all-period reduction require the proof note.
"""

from fractions import Fraction
from functools import reduce
from math import gcd, lcm
import hashlib
import json


def trim(polynomial):
    polynomial = list(polynomial)
    while polynomial and polynomial[-1] == 0:
        polynomial.pop()
    return polynomial


def primitive_positive_scale(polynomial):
    polynomial = trim(polynomial)
    if not polynomial:
        return []
    denominator = lcm(*(coefficient.denominator for coefficient in polynomial))
    integers = [int(coefficient * denominator) for coefficient in polynomial]
    common = reduce(gcd, (abs(coefficient) for coefficient in integers))
    return [Fraction(coefficient // common) for coefficient in integers]


def remainder(dividend, divisor):
    dividend = trim(dividend)
    divisor = trim(divisor)
    assert divisor
    while len(dividend) >= len(divisor):
        shift = len(dividend) - len(divisor)
        factor = dividend[-1] / divisor[-1]
        for index, coefficient in enumerate(divisor):
            dividend[index + shift] -= factor * coefficient
        dividend = trim(dividend)
    return dividend


def evaluate(polynomial, value):
    result = Fraction(0)
    for coefficient in reversed(polynomial):
        result = result * value + coefficient
    return result


def sign(value):
    return (value > 0) - (value < 0)


def variations(values):
    nonzero = [value for value in values if value]
    return sum(left != right for left, right in zip(nonzero, nonzero[1:]))


def main():
    polynomial = [Fraction(0)] * 37
    for degree, coefficient in {0: 31, 11: -720, 13: 720,
                                23: 720, 25: -720, 36: 31}.items():
        polynomial[degree] = Fraction(coefficient)
    derivative = [degree * polynomial[degree]
                  for degree in range(1, len(polynomial))]
    sequence = [primitive_positive_scale(polynomial),
                primitive_positive_scale(derivative)]
    while len(sequence[-1]) > 1:
        next_polynomial = primitive_positive_scale(
            [-coefficient for coefficient in remainder(sequence[-2], sequence[-1])]
        )
        assert next_polynomial
        assert len(next_polynomial) < len(sequence[-1])
        sequence.append(next_polynomial)
    at_zero = [sign(evaluate(entry, Fraction(0))) for entry in sequence]
    at_one = [sign(evaluate(entry, Fraction(1))) for entry in sequence]
    assert evaluate(polynomial, Fraction(0)) == 31
    assert evaluate(polynomial, Fraction(1)) == 62
    assert variations(at_zero) == variations(at_one) == 12
    assert len(sequence) == 26
    # Positive scaling at every Euclidean step preserves the Sturm variation rule.
    # No endpoint is a zero of the original polynomial. Equal variations prove
    # that it has no root on [0,1]; its value31 at0 fixes its strict positive sign.
    chain_as_integers = [[int(coefficient) for coefficient in entry]
                         for entry in sequence]
    chain_bytes = json.dumps(chain_as_integers, separators=(",", ":")).encode()
    # Also check the author's stronger explicit floor p(x)>1/64 by a
    # separate Sturm chain for64*p(x)-1, without using Bernstein data.
    shifted = [64 * coefficient for coefficient in polynomial]
    shifted[0] -= 1
    shifted_sequence = [primitive_positive_scale(shifted),
                        primitive_positive_scale([
                            degree * shifted[degree]
                            for degree in range(1, len(shifted))])]
    while len(shifted_sequence[-1]) > 1:
        shifted_next = primitive_positive_scale([
            -coefficient for coefficient in remainder(
                shifted_sequence[-2], shifted_sequence[-1])])
        assert shifted_next
        assert len(shifted_next) < len(shifted_sequence[-1])
        shifted_sequence.append(shifted_next)
    shifted_zero = [sign(evaluate(entry, Fraction(0)))
                    for entry in shifted_sequence]
    shifted_one = [sign(evaluate(entry, Fraction(1)))
                   for entry in shifted_sequence]
    assert len(shifted_sequence) == 26
    assert variations(shifted_zero) == variations(shifted_one) == 12
    assert evaluate(shifted, Fraction(0)) == 1983
    assert evaluate(shifted, Fraction(1)) == 3967
    shifted_bytes = json.dumps(
        [[int(coefficient) for coefficient in entry]
         for entry in shifted_sequence], separators=(",", ":")).encode()
    assert Fraction(96, 13) > Fraction(31, 5)
    receipt = {
        "reviewer": "ChatGPT, GPT-6 Astra Pro, /root/scope_audit",
        "primary_groups_added": 0,
        "independent_exact_review_groups": 1,
        "arithmetic": "Python integer and fractions.Fraction only",
        "polynomial_nonzero_coefficients": {
            str(degree): int(coefficient)
            for degree, coefficient in enumerate(polynomial) if coefficient
        },
        "sturm_degrees": [len(entry) - 1 for entry in sequence],
        "sturm_signs_at_zero": at_zero,
        "sturm_signs_at_one": at_one,
        "variations_at_zero": variations(at_zero),
        "variations_at_one": variations(at_one),
        "roots_in_closed_unit_interval": 0,
        "values_at_endpoints": [31, 62],
        "sturm_chain_sha256": hashlib.sha256(chain_bytes).hexdigest(),
        "strict_polynomial_positivity": True,
        "stronger_floor_sturm_check": {
            "polynomial": "64*p(x)-1",
            "variations_at_zero": variations(shifted_zero),
            "variations_at_one": variations(shifted_one),
            "values_at_endpoints": [1983, 3967],
            "number_of_sturm_polynomials": len(shifted_sequence),
            "roots_in_closed_unit_interval": 0,
            "chain_sha256": hashlib.sha256(shifted_bytes).hexdigest(),
            "conclusion": "p(x)>1/64 on [0,1]",
        },
        "universal_bound": "sup f_t < 31/(60*t) for t>=12 by the proof's analytic reduction",
        "magnetic_derivative_bound": "31/(5*(1+m)*t)",
        "old_vs_new_strict_comparison": "96/13 > 31/5",
        "excluded_claims": ["No numerical physical integral", "No positive electric-row sign", "No admissible critical mass", "No new milestone credit"],
    }
    print(json.dumps(receipt, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
