#!/usr/bin/env python3
"""Exact finite replay of the compensated positive rough reference.

The six-coordinate test algebra retains all of its fields and sources.
These checks do not prove cutoff-, volume-, or scale-uniform estimates.
"""
from fractions import Fraction
from pathlib import Path
import contextlib
import io
import json
import runpy

with contextlib.redirect_stdout(io.StringIO()):
    base = runpy.run_path(str(Path(__file__).with_name("verify_berezin_attachment.py")))
add, scale, mul = (base[name] for name in ("add", "scale", "mul"))
exp, integrate = (base[name] for name in ("exp", "integrate"))
quadratic, linear = (base[name] for name in ("quadratic", "linear"))
matrix_product, inverse = (base[name] for name in ("matrix_product", "inverse"))
fine, sources = base["fine"], base["sources"]
complete_interaction = base["complete_interaction"]


def det(matrix):
    matrix = [[Fraction(v) for v in row] for row in matrix]
    answer = Fraction(1)
    for i in range(len(matrix)):
        pivot = next((j for j in range(i, len(matrix)) if matrix[j][i]), None)
        if pivot is None:
            return Fraction(0)
        if pivot != i:
            matrix[i], matrix[pivot] = matrix[pivot], matrix[i]
            answer = -answer
        value = matrix[i][i]
        answer *= value
        for j in range(i + 1, len(matrix)):
            ratio = matrix[j][i] / value
            for k in range(i + 1, len(matrix)):
                matrix[j][k] -= ratio * matrix[i][k]
    return answer


def identity_tensor(matrix):
    return [[Fraction(matrix[i // 2][j // 2]) * (i % 2 == j % 2)
             for j in range(2 * len(matrix))]
            for i in range(2 * len(matrix))]


def symmetric_pivots(matrix):
    matrix = [[Fraction(v) for v in row] for row in matrix]
    out = []
    for i in range(len(matrix)):
        pivot = matrix[i][i]
        out.append(pivot)
        assert pivot > 0
        for j in range(i + 1, len(matrix)):
            for k in range(i + 1, len(matrix)):
                matrix[j][k] -= matrix[j][i] * matrix[i][k] / pivot
    return out


charge = [[Fraction(0) for _ in range(6)] for _ in range(6)]
for i in range(3):
    charge[2 * i][2 * i + 1] = 1
    charge[2 * i + 1][2 * i] = -1

good_sites = [[Fraction(2), Fraction(1, 2)],
              [Fraction(1, 2), Fraction(3)]]
cross = [Fraction(1), Fraction(2)]
good_pfaffian = det(good_sites)
good_inverse = inverse(good_sites)
cross_schur = sum(cross[i] * good_inverse[i][j] * cross[j]
                  for i in range(2) for j in range(2))
assert good_pfaffian == Fraction(23, 4)
assert cross_schur == Fraction(36, 23)
c, H = Fraction(1), Fraction(6)
mu = H + 2 * H**2 / c + c
assert mu == 79
compensation = exp(scale(mul(fine[4], fine[5]), mu))
cases = []

for name, rough in [
        ("negative_physical_pfaffian", Fraction(-2)),
        ("zero_physical_pfaffian", cross_schur),
        ("positive_physical_pfaffian", Fraction(2))]:
    actual_sites = [good_sites[0] + [cross[0]],
                    good_sites[1] + [cross[1]],
                    cross + [rough]]
    assert max(sum(abs(v) for v in row) for row in actual_sites) <= H
    good_margin = [[good_sites[i][j] - c * (i == j)
                    for j in range(2)] for i in range(2)]
    symmetric_pivots(good_margin)
    plus_sites = [list(row) for row in actual_sites]
    plus_sites[2][2] += mu
    plus_margin = [[plus_sites[i][j] - c / 2 * (i == j)
                    for j in range(3)] for i in range(3)]
    pivots = symmetric_pivots(plus_margin)
    actual = identity_tensor(actual_sites)
    plus = identity_tensor(plus_sites)
    K = matrix_product(charge, actual)
    K_plus = matrix_product(charge, plus)
    physical_pfaffian = integrate(exp(quadratic(K, fine)), range(6)).get(0, 0)
    positive_pfaffian = integrate(exp(quadratic(K_plus, fine)), range(6))[0]
    assert physical_pfaffian == det(actual_sites)
    assert positive_pfaffian == det(plus_sites) > 0
    schur_plus = rough + mu - cross_schur
    assert schur_plus >= c
    assert positive_pfaffian / good_pfaffian == schur_plus
    assert good_pfaffian / positive_pfaffian <= 1 / c

    checks = []
    for interacting, polynomial in [
            (False, {0: Fraction(1)}), (True, complete_interaction)]:
        physical = integrate(
            mul(exp(add(quadratic(K, fine), linear(sources, fine))),
                polynomial), range(6))
        auxiliary = integrate(
            mul(mul(exp(add(quadratic(K_plus, fine), linear(sources, fine))),
                    compensation), polynomial), range(6))
        assert physical == auxiliary
        checks.append({
            "complete_interaction": interacting,
            "nonzero_source_coefficients": len(physical),
            "every_coefficient_preserved": True,
        })
        if not interacting:
            top_sources = sum(1 << i for i in range(6, 12))
            assert physical[top_sources] == 1
            if rough == cross_schur:
                assert physical.get(0, 0) == 0
                assert physical[(1 << 10) | (1 << 11)] == good_pfaffian

    derivative = [
        [Fraction(0), Fraction(0), cross[0]],
        [Fraction(0), Fraction(0), cross[1]],
        [cross[0], cross[1], rough + mu - 1],
    ]
    interpolation_records = []
    for t in [Fraction(0), Fraction(1, 3), Fraction(1, 2), Fraction(1)]:
        current = [
            good_sites[0] + [t * cross[0]],
            good_sites[1] + [t * cross[1]],
            [t * cross[0], t * cross[1], 1 - t + t * (rough + mu)],
        ]
        margin = [[current[i][j] - c / 2 * (i == j)
                   for j in range(3)] for i in range(3)]
        symmetric_pivots(margin)
        trace = sum(matrix_product(inverse(current), derivative)[i][i]
                    for i in range(3))
        exact_schur = 1 - t + t * (rough + mu) - t**2 * cross_schur
        exact_log_derivative = (rough + mu - 1 - 2 * t * cross_schur) / exact_schur
        assert det(current) == good_pfaffian * exact_schur
        assert trace == exact_log_derivative
        # In the full six-coordinate matrix, half the trace is the same.
        full_trace = sum(
            matrix_product(inverse(identity_tensor(current)),
                           identity_tensor(derivative))[i][i] for i in range(6))
        assert full_trace / 2 == exact_log_derivative
        interpolation_records.append({
            "t": str(t),
            "schur": str(exact_schur),
            "exact_half_trace_log_derivative": str(exact_log_derivative),
        })
    cases.append({
        "case": name,
        "physical_pfaffian": str(physical_pfaffian),
        "positive_auxiliary_pfaffian": str(positive_pfaffian),
        "good_to_full_auxiliary_pfaffian_ratio": str(good_pfaffian / positive_pfaffian),
        "positive_margin_pivots": [str(v) for v in pivots],
        "source_checks": checks,
        "interpolation": interpolation_records,
    })

result = {
    "scope": "Exact finite full-coordinate algebra, not a uniform analytic proof",
    "fine_coordinates": 6,
    "original_sources": 6,
    "c": str(c),
    "H": str(H),
    "mu": str(mu),
    "good_pfaffian": str(good_pfaffian),
    "all_physical_pfaffian_signs_retained": True,
    "singular_physical_source_saturation_retained": True,
    "opposite_rough_quadratic_kept_exactly": True,
    "cases": cases,
}
Path(__file__).with_name("positive_rough_reference_certificate.json").write_text(
    json.dumps(result, indent=2) + "\n")
print(json.dumps(result, indent=2))
