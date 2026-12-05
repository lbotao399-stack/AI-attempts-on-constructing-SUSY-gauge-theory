#!/usr/bin/env python3
"""Exact full twelve-coordinate vertex replay.

The charge is the original four-spin matrix tensored with all three
adjoint colors.  The dense charge-compatible coefficients are an algebraic
fixture, not a gauge configuration or a test of the analytic tube theorem.
The Pfaffian is evaluated with its sign, then divided by its signed
constant coefficient.  No determinant square root is selected.
"""

from fractions import Fraction
from functools import lru_cache
from math import comb
import json

import sympy as s


DEGREE = 6
checks = {}


def record(group):
    checks[group] = checks.get(group, 0) + 1


def compositions(n):
    if n == 0:
        yield ()
    else:
        for first in range(1, n + 1):
            for tail in compositions(n - first):
                yield (first,) + tail


def cyclic(word):
    return min(word[i:] + word[:i] for i in range(len(word)))


def multiply_polynomials(left, right):
    result = [Fraction(0)] * (DEGREE + 1)
    for i, a in enumerate(left):
        if a:
            for j, b in enumerate(right[: DEGREE + 1 - i]):
                if b:
                    result[i + j] += a * b
    return tuple(result)


charge_spin = s.Matrix([
    [0, -1, 0, 0],
    [1, 0, 0, 0],
    [0, 0, 0, 1],
    [0, 0, -1, 0],
])
charge = s.kronecker_product(charge_spin, s.eye(3))
assert charge.shape == (12, 12)
assert charge.T == -charge and charge.T * charge == s.eye(12)
record("complete_charge_and_noncommutativity")

coefficients = [s.eye(12)]
actions = [charge]
for degree in range(1, DEGREE + 1):
    action = s.zeros(12)
    for i in range(12):
        for j in range(i + 1, 12):
            value = s.Rational(
                ((i + 1) * (j + 2) * (degree + 1)
                 + (j - i) ** (degree % 3 + 1)) % 11 - 5,
                8,
            )
            action[i, j] = value
            action[j, i] = -value
    coefficient = charge.inv() * action
    assert coefficient.T * charge == charge * coefficient
    assert any(coefficient[i, j] for i in range(12)
               for j in range(12) if i // 3 != j // 3)
    coefficients.append(coefficient)
    actions.append(action)
    record("complete_charge_and_noncommutativity")

assert coefficients[1] * coefficients[2] != coefficients[2] * coefficients[1]
assert s.trace(coefficients[1] ** 2 * coefficients[2] ** 2) != s.trace(
    coefficients[1] * coefficients[2] * coefficients[1] * coefficients[2])
record("complete_charge_and_noncommutativity")

entries = {
    (i, j): tuple(Fraction(actions[d][i, j]) for d in range(DEGREE + 1))
    for i in range(12) for j in range(i + 1, 12)
}


@lru_cache(None)
def signed_pfaffian(indices):
    if not indices:
        return (Fraction(1),) + (Fraction(0),) * DEGREE
    first, rest = indices[0], indices[1:]
    total = [Fraction(0)] * (DEGREE + 1)
    for position, other in enumerate(rest, 1):
        remaining = tuple(i for i in rest if i != other)
        term = multiply_polynomials(
            entries[first, other], signed_pfaffian(remaining))
        sign = 1 if position % 2 else -1
        for degree, value in enumerate(term):
            total[degree] += sign * value
    return tuple(total)


raw_pfaffian = signed_pfaffian(tuple(range(12)))
assert raw_pfaffian[0] == -1
record("signed_odd_cell_orientation")
pfaffian_ratio = [v / raw_pfaffian[0] for v in raw_pfaffian]
log_coefficients = [Fraction(0)] * (DEGREE + 1)
inverse_coefficients = [s.eye(12)]
counts = []

for degree in range(1, DEGREE + 1):
    # Independent scalar identity: P' = (log P)' P.
    log_coefficients[degree] = pfaffian_ratio[degree] - sum(
        Fraction(j, degree) * log_coefficients[j] * pfaffian_ratio[degree - j]
        for j in range(1, degree)
    )

    full = list(compositions(degree))
    cyclic_classes = {cyclic(word) for word in full}
    reversal_classes = {
        min(cyclic(word), cyclic(tuple(reversed(word)))) for word in full
    }
    assert len(full) == 2 ** (degree - 1)
    for length in range(1, degree + 1):
        assert sum(len(word) == length for word in full) == comb(degree - 1, length - 1)
        record("ordered_composition_multiplicity")
    counts.append((len(full), len(cyclic_classes), len(reversal_classes)))

    trace_coefficient = s.Integer(0)
    inverse_coefficient = s.zeros(12)
    for word in full:
        product = s.eye(12)
        reverse_product = s.eye(12)
        for order in word:
            product = product * coefficients[order]
        for order in reversed(word):
            reverse_product = reverse_product * coefficients[order]
        assert s.trace(product) == s.trace(reverse_product)
        record("complete_trace_reversal")
        trace_coefficient += (
            s.Rational((-1) ** (len(word) + 1), 2 * len(word))
            * s.trace(product)
        )
        inverse_coefficient += (-1) ** len(word) * product
    assert Fraction(trace_coefficient) == log_coefficients[degree]
    record("signed_pfaffian_against_complete_log_vertex")
    inverse_coefficients.append(inverse_coefficient)

    left = s.zeros(12)
    right = s.zeros(12)
    for j in range(degree + 1):
        left += coefficients[j] * inverse_coefficients[degree - j]
        right += inverse_coefficients[degree - j] * coefficients[j]
    assert left == s.zeros(12) and right == s.zeros(12)
    record("complete_ordered_inverse_two_sides")

assert counts == [
    (1, 1, 1), (2, 2, 2), (4, 3, 3),
    (8, 5, 5), (16, 7, 7), (32, 13, 12),
]
record("cyclic_and_charge_reversal_class_counts")

assert Fraction(8, 2047) < Fraction(1, 255)
record("rational_analytic_margins")
assert Fraction(8, 16383) + Fraction(1, 1023) == Fraction(8189, 5586603)
record("rational_analytic_margins")
assert Fraction(1, 624) - Fraction(8189, 5586603) == Fraction(52963, 387337808)
record("rational_analytic_margins")
assert Fraction(1, 156) - Fraction(1, 624) == Fraction(1, 208)
record("rational_analytic_margins")
assert Fraction(208, 1023) + 52 < 53
record("rational_analytic_margins")
assert 240**2 * 8 == 460800 and 3 * 460800 == 1382400
record("rational_analytic_margins")

print(json.dumps({
    "status": "passed",
    "full_spin_color_coordinates": 12,
    "ordered_words_through_degree_six": sum(row[0] for row in counts),
    "checks": checks,
    "scope": "exact full-matrix coefficient algebra and rational constants; no gauge integral or milestone",
}, indent=2))
