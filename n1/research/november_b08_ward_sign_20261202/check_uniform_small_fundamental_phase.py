#!/usr/bin/env python3
"""Exact finite checks for uniform_small_fundamental_phase.md.

These verify local path, projection, Clifford, and constant identities.
They do not numerically evaluate the existential admissibility threshold,
the infinite-sequence index pairing, or any gauge-integrated Ward sign.
"""

from fractions import Fraction
from itertools import combinations, permutations
import json
from pathlib import Path

import sympy as sp


checks = []


def require(name, condition):
    if not bool(condition):
        raise AssertionError(name)
    checks.append(name)


maximum_swaps = 0
for order in permutations(range(4)):
    vertices = [frozenset(order[:j]) for j in range(5)]
    for i, j, k in combinations(range(5), 3):
        first = sorted(vertices[j] - vertices[i])
        second = sorted(vertices[k] - vertices[j])
        word = first + second
        inversions = sum(word[a] > word[b]
                         for a in range(len(word))
                         for b in range(a + 1, len(word)))
        actual = 0
        current = list(word)
        for b in range(len(current)):
            for a in range(len(current) - 1 - b):
                if current[a] > current[a + 1]:
                    current[a], current[a + 1] = current[a + 1], current[a]
                    actual += 1
        maximum_swaps = max(maximum_swaps, actual)
        require(f"triangle_{order}_{i}{j}{k}",
                current == sorted(vertices[k] - vertices[i])
                and len(set(word)) == len(word)
                and actual == inversions <= len(first) * len(second) <= 4)
require("triangle_bound_is_attained", maximum_swaps == 4)


def reduced(word):
    out = []
    for symbol in word:
        if out and out[-1] == -symbol:
            out.pop()
        else:
            out.append(symbol)
    return out


def inverse(word):
    return [-x for x in reversed(word)]


edge = {(0, 1): [1], (1, 2): [2], (2, 0): [3]}
edge.update({(b, a): inverse(word) for (a, b), word in list(edge.items())})
holonomy = [1, 2, 3]
conjugations = {
    (0, 1, 2): ([], False),
    (1, 2, 0): ([1], False),
    (2, 0, 1): ([1, 2], False),
    (0, 2, 1): ([], True),
    (1, 0, 2): ([1], True),
    (2, 1, 0): ([1, 2], True),
}
for order, (conjugator, reversed_orientation) in conjugations.items():
    a, b, c = order
    actual = edge[a, b] + edge[b, c] + edge[c, a]
    center = inverse(holonomy) if reversed_orientation else holonomy
    expected = inverse(conjugator) + center + conjugator
    require(f"triangle_reordering_{order}", reduced(actual) == reduced(expected))

identity2 = sp.eye(2)
sigma = [sp.Matrix([[0, 1], [1, 0]]),
         sp.Matrix([[0, -sp.I], [sp.I, 0]]),
         sp.diag(1, -1)]
unitaries = [identity2,
             (3 * identity2 + 4 * sp.I * sigma[0]) / 5,
             (5 * identity2 + 12 * sp.I * sigma[1]) / 13,
             (8 * identity2 + 15 * sp.I * sigma[2]) / 17]
unitaries.append(unitaries[1] * unitaries[2])
for i, unitary in enumerate(unitaries):
    require(f"fundamental_unitary_{i}",
            sp.simplify(unitary.H * unitary) == identity2 and sp.simplify(unitary.det()) == 1)
weights = sp.Matrix([1, 2, 2, 4, 12]) / 13
first_derivative = sp.Matrix([2, -1, 0, 0, 0])
second_derivative = sp.Matrix([2, 0, -1, 0, 0])


def frame(coefficients):
    return sp.Matrix.vstack(*[coefficients[i] * unitaries[i] for i in range(5)])


def expanded(matrix):
    return matrix.applyfunc(sp.expand)


S = expanded(frame(weights))
dS = [expanded(frame(first_derivative)), expanded(frame(second_derivative))]
P = expanded(S * S.H)
dP = [expanded(matrix * S.H + S * matrix.H) for matrix in dS]
require("partition_square_sum", (weights.T * weights)[0] == 1)
require("frame_isometry", expanded(S.H * S) == identity2)
require("flat_projection", expanded(P * P - P) == sp.zeros(10))
for i in range(2):
    require(f"flat_frame_connection_{i}", expanded(S.H * dS[i]) == sp.zeros(2))
curvature = expanded(dP[0] * dP[1] - dP[1] * dP[0])
require("flat_projected_curvature",
        expanded(expanded(P * curvature) * P) == sp.zeros(10))
quaternion = sp.kronecker_product(sp.eye(5), sp.I * sigma[1])
require("quaternionic_projection",
        expanded(quaternion * sp.conjugate(P) - P * quaternion) == sp.zeros(10))
require("quaternionic_square", quaternion * sp.conjugate(quaternion) == -sp.eye(10))

gamma = [sp.kronecker_product(sigma[0], sigma[0]),
         sp.kronecker_product(sigma[0], sigma[1]),
         sp.kronecker_product(sigma[0], sigma[2]),
         sp.kronecker_product(sigma[1], identity2)]
gamma5 = gamma[0] * gamma[1] * gamma[2] * gamma[3]
identity4 = sp.eye(4)
c = [-gamma5 * matrix for matrix in gamma]
for i in range(4):
    require(f"skew_clifford_{i}", c[i].H == -c[i] and c[i] * c[i] == -identity4)
    require(f"grading_anticommutation_{i}", gamma5 * c[i] + c[i] * gamma5 == sp.zeros(4))
    H_forward = -gamma5 * (identity4 - gamma[i]) / 2
    H_backward = -gamma5 * (identity4 + gamma[i]) / 2
    require(f"wilson_forward_coefficient_{i}", (c[i] + gamma5) / 2 == -H_forward)
    require(f"wilson_backward_coefficient_{i}", (-c[i] + gamma5) / 2 == -H_backward)
for i, j in combinations(range(4), 2):
    require(f"clifford_pair_{i}{j}", c[i] * c[j] + c[j] * c[i] == sp.zeros(4))
require("wilson_constant_coefficient", gamma5 * (-4 + sp.Rational(1, 2)) == -gamma5 * (4 - sp.Rational(1, 2)))
require("grading_square_trace", gamma5 * gamma5 == identity4 and sp.trace(gamma5) == 0)
J_linear = gamma[1] * gamma[3]
require("kramers_square", J_linear * sp.conjugate(J_linear) == -identity4)
for i in range(4):
    require(f"kramers_gamma_{i}", J_linear * sp.conjugate(gamma[i]) == gamma[i] * J_linear)
require("kramers_grading", J_linear * sp.conjugate(gamma5) == gamma5 * J_linear)

delta = Fraction(1, 60)
require("resolvent_radius", 1 / (Fraction(1, 2) - delta) <= 4)
require("derivative_resolvent_sum", Fraction(32 + 64 + 32, 2) == 64)
require("projection_derivative_bound", 2 + 64 * delta == Fraction(46, 15) < 4)
curvature_coefficient = 4 * 2 * 4**2 + 2 * 64 * 4 + 2 * 2 * 64 + 2 * 2**2 * 4
require("curvature_expansion", curvature_coefficient == 928 <= 1024)
require("fundamental_curvature_constant", 1024 * 4 == 4096)
require("adjoint_curvature_constant", 2 * 4096 == 8192)
require("november_admissible_gap", 1 - 60 * Fraction(1, 240) == Fraction(3, 4))
require("strict_quarter_gap", sp.sqrt(3) > sp.Rational(3, 2))
x = sp.symbols("x")
fundamental = sp.series(sp.exp(x) + sp.exp(-x), x, 0, 3).removeO()
adjoint = sp.series(sp.exp(2*x) + 1 + sp.exp(-2*x), x, 0, 3).removeO()
require("adjoint_index_multiplier",
        fundamental.coeff(x, 2) == 1 and adjoint.coeff(x, 2) == 4)

receipt = {
    "status": "passed",
    "checks_passed": len(checks),
    "ordered_simplex_triangles": 24 * 10,
    "maximum_adjacent_coordinate_swaps": maximum_swaps,
    "scope": "Exact finite local identities only; no numeric universal threshold and no integrated Ward sign.",
    "claims_not_checked_by_this_script": [
        "The Hanke-Schick/Kubota infinite-sequence index pairing",
        "The value of the existential universal threshold rho_0",
        "Any signed gauge-integrated partition or Ward numerator"
    ]
}
output = Path(__file__).with_name("uniform_small_fundamental_phase_checks.json")
output.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
print(json.dumps(receipt, indent=2))
