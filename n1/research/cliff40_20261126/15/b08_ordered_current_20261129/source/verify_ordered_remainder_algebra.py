#!/usr/bin/env python3
"""Exact source-order, color, thermal-placement and constant checks.

This checks the displayed algebra in complete_ordered_remainder_bounds.md.
It neither evaluates the interacting integral nor bounds its current ratio.
"""

from __future__ import annotations

import json
from pathlib import Path

import sympy as sp


def reduce_word(word):
    output = []
    for letter in word:
        if output and (output[-1], letter) in (("M", "inverse_M"), ("inverse_M", "M")):
            output.pop()
        else:
            output.append(letter)
    return tuple(output)


def clean(polynomial):
    result = {}
    for word, coefficient in polynomial.items():
        reduced = reduce_word(word)
        result[reduced] = result.get(reduced, 0) + coefficient
    return {word: sp.expand(coefficient) for word, coefficient in result.items() if sp.expand(coefficient) != 0}


def add(*polynomials):
    result = {}
    for polynomial in polynomials:
        for word, coefficient in polynomial.items():
            result[word] = result.get(word, 0) + coefficient
    return clean(result)


def scale(coefficient, polynomial):
    return clean({word: coefficient * value for word, value in polynomial.items()})


def product(*polynomials):
    result = {(): sp.Integer(1)}
    for polynomial in polynomials:
        next_result = {}
        for left, left_coefficient in result.items():
            for right, right_coefficient in polynomial.items():
                word = reduce_word(left + right)
                next_result[word] = next_result.get(word, 0) + left_coefficient * right_coefficient
        result = clean(next_result)
    return result


def letter(name):
    return {(name,): sp.Integer(1)}


def derivative(polynomial):
    """Formal Leibniz derivative: M'=J, (M^-1)'=-M^-1 J M^-1."""
    differentiated = []
    for word, coefficient in polynomial.items():
        for index, name in enumerate(word):
            if name == "M":
                middle = letter("J")
            elif name == "inverse_M":
                middle = scale(-1, product(letter("inverse_M"), letter("J"), letter("inverse_M")))
            else:
                continue
            differentiated.append(scale(coefficient, product({word[:index]: 1}, middle, {word[index + 1:]: 1})))
    return add(*differentiated)


def equal(left, right):
    assert add(left, scale(-1, right)) == {}


M = letter("M")
inverse_M = letter("inverse_M")
J = letter("J")
c = letter("c")
c_dagger = letter("c_dagger")
identity = {(): sp.Integer(1)}

groups = []

# Annihilator: coefficients of D and of the identity, after moving D right.
source = product(c, M, M)
left_D = scale(2, product(inverse_M, source, inverse_M))
left_constant = add(
    scale(2, product(inverse_M, source, derivative(inverse_M))),
    product(inverse_M, derivative(source), inverse_M),
)
balanced_source = product(inverse_M, c, M)
connection = add(product(inverse_M, J), scale(-1, product(J, inverse_M)))
equal(left_D, scale(2, balanced_source))
equal(left_constant, product(balanced_source, connection))
groups.append({"group": "annihilator_noncommutative_first_order_identity", "passed": True, "formal_coefficients": 2})

# Creator: D differentiates the balanced creator on the right.
source = product(M, M, c_dagger)
left_D = scale(2, product(inverse_M, source, inverse_M))
left_constant = add(
    scale(2, product(inverse_M, source, derivative(inverse_M))),
    product(inverse_M, derivative(source), inverse_M),
)
balanced_source = product(M, c_dagger, inverse_M)
equal(left_D, scale(2, balanced_source))
equal(left_constant, add(scale(2, derivative(balanced_source)), product(connection, balanced_source)))
groups.append({"group": "creator_noncommutative_first_order_identity", "passed": True, "formal_coefficients": 2})

# The scalar half-density derivative occurs with opposite signs.
alpha = sp.Symbol("scalar_log_half_derivative", commutative=True)
left_log_derivative = add(scale(alpha, identity), product(inverse_M, J))
right_log_derivative = add(scale(alpha, identity), product(J, inverse_M))
equal(add(left_log_derivative, scale(-1, right_log_derivative)), connection)
groups.append({"group": "potential_scalar_derivative_cancellation", "passed": True})

# Exact full-color Schur coefficient, without discarding an epsilon entry.
h = sp.symbols("h_0:3", real=True)
schur_difference = 4 * sum(value**2 for value in h) - sum(sum(h[column] for column in range(3) if column != row)**2 for row in range(3))
assert sp.expand(schur_difference - sum((h[left] - h[right])**2 for left in range(3) for right in range(left + 1, 3))) == 0
nonzero_entries = sum(1 for row in range(3) for column in range(3) for color in range(3) if sp.LeviCivita(row, column, color) != 0)
assert nonzero_entries == 6
groups.append({"group": "complete_epsilon_operator_schur_coefficient", "passed": True, "retained_epsilon_entries": nonzero_entries, "squared_bound": 4})

# The two boundary half-powers and both Holder powers remain exact.
N, t = sp.symbols("N t", positive=True)
left_arc = (t - 2) / 2 + sp.Rational(1, 2)
right_arc = (N - t - 2) / 2 + sp.Rational(1, 2)
left_holder = 2 * (N - 2) / (t - 1)
right_holder = 2 * (N - 2) / (N - t - 1)
assert sp.simplify(left_arc - (t - 1) / 2) == 0
assert sp.simplify(right_arc - (N - t - 1) / 2) == 0
assert sp.simplify(1 / left_holder + 1 / right_holder - sp.Rational(1, 2)) == 0
assert sp.simplify(left_arc * left_holder - (N - 2)) == 0
assert sp.simplify(right_arc * right_holder - (N - 2)) == 0
assert sp.simplify(2 + (N - 2) - N) == 0
groups.append({"group": "both_thermal_arcs_and_holder_exponents", "passed": True, "trace_power": "N-2", "transfer_norm_power": 2})

# Retained moment coefficients, complete spinor/color sums, and beta=4 log N.
beta = sp.Symbol("beta", positive=True)
local_score_squared = (4 / beta**2) * 3 * (3 * beta / 2)
assert sp.simplify(local_score_squared - 18 / beta) == 0
local_haar = 2 * (3 * beta / 2)
assert sp.simplify(local_haar - 3 * beta) == 0
full_score = 2 * 4 * 3 / beta * sp.sqrt(local_score_squared)
full_haar = 2 * 2 * 3 * 2 / beta**2 * local_haar
assert sp.simplify(full_score - 72 * sp.sqrt(2) / beta**sp.Rational(3, 2)) == 0
assert sp.simplify(full_haar - 72 / beta) == 0
assert 72**2 * 6**3 == 1119744
assert 1119744 // 16 == 69984 and 1119744 % 16 == 0
assert sp.simplify(4 * sp.sqrt(2) / 4**sp.Rational(3, 2) - 1 / sp.sqrt(2)) == 0
groups.append({"group": "complete_spinor_color_spatial_constants", "passed": True, "score_coefficient_squared": 10368, "haar_coefficient": 72, "relative_square_coefficient": 1119744, "running_beta_square_coefficient": 69984})

report = {
    "input_commit": "5e49efec45e599cbc7fc8d06a092b9505f2b8b79",
    "scientific_scope": "Exact formal source-order algebra and complete bound bookkeeping; no physical integral or current-relative smallness check.",
    "exact_check_groups": len(groups),
    "all_passed": all(item["passed"] for item in groups),
    "groups": groups,
}
destination = Path(__file__).with_name("ordered_remainder_checks.json")
destination.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
print(json.dumps(report, indent=2))
