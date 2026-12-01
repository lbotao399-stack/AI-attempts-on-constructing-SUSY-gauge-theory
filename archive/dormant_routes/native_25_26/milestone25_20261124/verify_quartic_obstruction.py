#!/usr/bin/env python3
"""Exact checks for C07's coefficient, measure, and locality distinctions.

Every test retains four spin components and three color components per site.
The finite matrix example is a counterexample to an inference from locality
and variance; it is not offered as the project's gauge regulator.
"""

from fractions import Fraction
from itertools import combinations
from math import comb
from pathlib import Path
import json

import sympy as sp


def rational(value):
    value = sp.cancel(value)
    assert value.is_Rational, value
    return Fraction(int(value.p), int(value.q))


def array(matrix):
    return [[rational(matrix[i, j]) for j in range(matrix.cols)]
            for i in range(matrix.rows)]


def pfaffian(matrix):
    """Exact antisymmetric elimination; no determinant square-root choice."""
    a = [list(row) for row in matrix]
    n = len(a)
    result = Fraction(1)
    for k in range(0, n, 2):
        pivot = next((j for j in range(k + 1, n) if a[k][j]), None)
        if pivot is None:
            return Fraction(0)
        if pivot != k + 1:
            a[pivot], a[k + 1] = a[k + 1], a[pivot]
            for row in a:
                row[pivot], row[k + 1] = row[k + 1], row[pivot]
            result = -result
        entry = a[k][k + 1]
        result *= entry
        for i in range(k + 2, n):
            for j in range(i + 1, n):
                a[i][j] -= (a[k][i] * a[k + 1][j]
                            - a[k][j] * a[k + 1][i]) / entry
                a[j][i] = -a[i][j]
    return result


def pfaffian_four(matrix, labels):
    i, j, k, ell = labels
    return (matrix[i][j] * matrix[k][ell]
            - matrix[i][k] * matrix[j][ell]
            + matrix[i][ell] * matrix[j][k])


def quadratic_pairs(matrix):
    return {(i, j): matrix[i][j]
            for i in range(len(matrix)) for j in range(i + 1, len(matrix))
            if matrix[i][j]}


def half_exterior_square(pairs):
    """All fourth coefficients of one half the complete quadratic square."""
    answer = {}
    for (left, a), (right, b) in combinations(pairs.items(), 2):
        word = left + right
        if len(set(word)) != 4:
            continue
        inversions = sum(word[i] > word[j]
                         for i in range(4) for j in range(i + 1, 4))
        key = tuple(sorted(word))
        answer[key] = answer.get(key, Fraction(0)) + (-1)**inversions * a * b
    return {key: value for key, value in answer.items() if value}


def weighted_mean(matrices, weights):
    n = len(matrices[0])
    return [[sum((weight * matrix[i][j]
                  for weight, matrix in zip(weights, matrices)), Fraction(0))
             for j in range(n)] for i in range(n)]


def all_fourth_coefficients(matrices, weights):
    """Compare Pfaffian coefficient extraction with exterior multiplication."""
    n = len(matrices[0])
    exterior = [half_exterior_square(quadratic_pairs(matrix))
                for matrix in matrices]
    mean = weighted_mean(matrices, weights)
    mean_square = half_exterior_square(quadratic_pairs(mean))
    density, action = {}, {}
    for labels in combinations(range(n), 4):
        direct = sum((weight * pfaffian_four(matrix, labels)
                      for weight, matrix in zip(weights, matrices)), Fraction(0))
        independently = sum((weight * terms.get(labels, Fraction(0))
                             for weight, terms in zip(weights, exterior)), Fraction(0))
        assert direct == independently
        coefficient = -direct + mean_square.get(labels, Fraction(0))
        if direct:
            density[labels] = direct
        if coefficient:
            action[labels] = coefficient
    return density, action


identity_two = sp.eye(2)
zero_two = sp.zeros(2)
pauli = [sp.Matrix([[0, 1], [1, 0]]),
         sp.Matrix([[0, -sp.I], [sp.I, 0]]), sp.diag(1, -1)]
epsilon = sp.Matrix([[0, 1], [-1, 0]])
gamma = [sp.diag(1, 1, -1, -1)] + [
    zero_two.row_join(sp.I * item).col_join(
        (-sp.I * item).row_join(zero_two)) for item in pauli]
charge_four = zero_two.row_join(epsilon).col_join(epsilon.row_join(zero_two))
chirality_four = gamma[0] * gamma[1] * gamma[2] * gamma[3]
odd_four = gamma[1] * gamma[2] * gamma[3]

charge = sp.kronecker_product(sp.eye(3), charge_four)
chirality = sp.kronecker_product(sp.eye(3), chirality_four)
odd = sp.kronecker_product(sp.eye(3), odd_four)
identity = sp.eye(12)
assert odd.T == -odd
assert odd * odd == -identity
assert odd.T * charge == charge * odd
assert chirality * odd == -odd * chirality
assert charge.T == -charge


def site_dirac(t):
    return 2 * t * odd * (2 * identity + t * odd).inv()


g = sp.Rational(1, 4)
alpha = rational(2 * g**2 / (4 + g**2))
beta = rational(4 * g / (4 + g**2))
positive, negative = site_dirac(g), site_dirac(-g)
for matrix in (positive, negative):
    assert matrix.T * charge == charge * matrix
    assert matrix.H == chirality * matrix * chirality
    assert matrix + matrix.H == matrix.H * matrix
    assert (charge * matrix).T == -charge * matrix
assert positive == sp.Rational(alpha.numerator, alpha.denominator) * identity + sp.Rational(beta.numerator, beta.denominator) * odd

volume_checks = []
for sites in (1, 2, 3):
    full_charge = sp.diag(*([charge] * sites))
    full_odd = sp.diag(*([odd] * sites))
    full_positive = sp.diag(*([positive] * sites))
    full_negative = sp.diag(*([negative] * sites))
    matrices = [array(full_charge * full_positive),
                array(full_charge * full_negative)]
    density, action = all_fourth_coefficients(
        matrices, [Fraction(1, 2), Fraction(1, 2)])
    full_charge_odd = array(full_charge * full_odd)
    for labels in combinations(range(12 * sites), 4):
        assert action.get(labels, Fraction(0)) == -beta**2 * pfaffian_four(full_charge_odd, labels)
    root_norm = sum((abs(value) for labels, value in action.items() if 0 in labels), Fraction(0))
    assert root_norm == (6 * sites - 1) * beta**2
    pf_normalization = pfaffian(array(2 * full_charge))
    physical_factors = [pfaffian(matrix) / pf_normalization for matrix in matrices]
    expected_factor = rational((g**6 / (4 + g**2)**3)**sites)
    assert physical_factors == [expected_factor, expected_factor]
    deterministic_density, deterministic_action = all_fourth_coefficients(
        [matrices[0]], [Fraction(1)])
    assert deterministic_action == {}
    if sites >= 2:
        assert deterministic_density[(0, 1, 12, 13)] == beta**2
        assert action[(0, 1, 12, 13)] == -beta**2
    volume_checks.append({
        "sites": sites,
        "grassmann_coordinates": 12 * sites,
        "all_quartic_entries_checked": comb(12 * sites, 4),
        "exact_log_quartic_matches_full_covariance": True,
        "deterministic_gaussian_log_quartic_zero": True,
        "physical_pfaffian_factor_each_sign": str(expected_factor),
        "unordered_rooted_absolute_norm": str(root_norm),
        "ordered_rooted_absolute_norm": str(6 * root_norm),
        "rooted_norm_formula": "(6*sites-1)*beta^2; ordered version is six times this",
        "variance_trace_per_site": str(12 * beta**2),
    })

# A separate exact measure-change example with unequal physical Pfaffians.
different_t = [sp.Rational(1, 4), sp.Rational(1, 2)]
different_matrices = [array(charge * site_dirac(t)) for t in different_t]
different_factors = [pfaffian(matrix) / pfaffian(array(2 * charge))
                     for matrix in different_matrices]
assert different_factors == [Fraction(1, 65**3), Fraction(1, 17**3)]
physical_weights = [value / sum(different_factors) for value in different_factors]
_, lifted_action = all_fourth_coefficients(different_matrices, [Fraction(1, 2)] * 2)
_, reweighted_action = all_fourth_coefficients(different_matrices, physical_weights)
assert lifted_action[(0, 1, 2, 3)] != reweighted_action[(0, 1, 2, 3)]

# Exact twelve-variable Gaussian/Wick calculation for the actual vacuum
# Pfaffian weight det(M^T M). Unit variance suffices by homogeneity.
variables = sp.symbols("m0:12")
mean_matrix = sp.Matrix(4, 3, variables)
determinant = sp.Poly((mean_matrix.T * mean_matrix).det(), *variables)


def wick_moment(powers):
    result = 1
    for exponent in powers:
        if exponent % 2:
            return 0
        for factor in range(exponent - 1, 0, -2):
            result *= factor
    return result


def determinant_moment(extra=()):
    answer = sp.Integer(0)
    for powers, coefficient in determinant.terms():
        powers = list(powers)
        for index in extra:
            powers[index] += 1
        answer += coefficient * wick_moment(powers)
    return sp.expand(answer)


normalization = determinant_moment()
assert normalization == 24
weighted_second = sp.Matrix(12, 12, lambda i, j: determinant_moment((i, j)))
assert weighted_second == 36 * sp.eye(12)
assert weighted_second / normalization == sp.Rational(3, 2) * sp.eye(12)
assert sum(weighted_second.diagonal()) == 432

certificate = {
    "arithmetic": "Exact rational matrix/Grassmann arithmetic and integer Gaussian moments",
    "status": "All assertions passed; this does not certify C07 completion",
    "scope": "No physical modes are deleted. Full 12-coordinate site matrices are used. The globally correlated toy law refutes an inference, not the specified gauge regulator.",
    "g": str(g), "alpha": str(alpha), "beta": str(beta),
    "majorana_chirality_and_ginsparg_wilson_identities": True,
    "volume_checks": volume_checks,
    "physical_reweighting_check": {
        "t_values": [str(value) for value in different_t],
        "pfaffian_factors": [str(value) for value in different_factors],
        "physical_weights": [str(value) for value in physical_weights],
        "lifted_log_quartic_0123": str(lifted_action[(0, 1, 2, 3)]),
        "physical_reweighted_log_quartic_0123": str(reweighted_action[(0, 1, 2, 3)]),
    },
    "actual_vacuum_pfaffian_gaussian_check": {
        "all_mean_coordinates_retained": 12,
        "all_covariance_entries_checked": 144,
        "gaussian_det_gram_expectation_at_unit_variance": str(normalization),
        "gaussian_m00_squared_times_det_gram": str(weighted_second[0, 0]),
        "weighted_covariance_factor": "3/2",
        "weighted_mean_squared_radius": "18 times the original coordinate variance",
        "pfaffian_normalization_with_factor_four": "96 times the cube of the original coordinate variance",
        "regression_covariance_correction": "one half of the original covariance of the conditional Gaussian mean given the twelve mean coordinates",
    },
}
output = Path(__file__).with_name("quartic_certificate.json")
output.write_text(json.dumps(certificate, indent=2) + "\n")
print(json.dumps({"status": certificate["status"],
                  "quartic_entries_checked": sum(item["all_quartic_entries_checked"] for item in volume_checks),
                  "mean_covariance_entries_checked": 144,
                  "certificate": str(output)}, indent=2))
