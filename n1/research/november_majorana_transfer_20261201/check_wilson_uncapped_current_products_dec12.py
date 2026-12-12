#!/usr/bin/env python3
"""Exact complete-spinor check of the new two-cut determinant identities.

This checks finite algebra, not the inherited gauge probability estimates.
The fixture has four temporal sites and one site in each spatial direction,
with all four spinor and three adjoint-color entries at every site.
Noncommuting real orthogonal spatial and temporal links and a nonconstant
site-mass profile are retained. Every comparison uses the full 48 by 48
inverse, including both cuts and all spatial Wilson terms.
"""

from __future__ import annotations

import json
from pathlib import Path

import sympy as sp


HERE = Path(__file__).resolve().parent
INPUT_MAIN = "64c71169bc8e64d511c79e6a0814c296cbf57b78"


def equal(actual: sp.MatrixBase | sp.Expr, expected: sp.MatrixBase | sp.Expr,
          label: str) -> None:
    difference = actual - expected
    if isinstance(difference, sp.MatrixBase):
        if any(sp.cancel(value) != 0 for value in difference):
            raise AssertionError(label)
    elif sp.cancel(difference) != 0:
        raise AssertionError(label)


def gamma_matrices() -> tuple[list[sp.Matrix], sp.Matrix]:
    zero = sp.zeros(2)
    sigma = [sp.Matrix([[0, 1], [1, 0]]),
             sp.Matrix([[0, -sp.I], [sp.I, 0]]),
             sp.diag(1, -1)]
    gamma = [sp.diag(1, 1, -1, -1)]
    gamma.extend(sp.BlockMatrix([[zero, sp.I * entry],
                                 [-sp.I * entry, zero]]).as_explicit()
                 for entry in sigma)
    epsilon = sp.Matrix([[0, 1], [-1, 0]])
    charge = sp.BlockMatrix([[zero, epsilon], [epsilon, zero]]).as_explicit()
    for axis in range(4):
        equal(gamma[axis] ** 2, sp.eye(4), f"gamma square {axis}")
        equal(gamma[axis].H, gamma[axis], f"gamma Hermiticity {axis}")
        equal(charge * gamma[axis], -gamma[axis].T * charge,
              f"charge sign {axis}")
        for other in range(axis):
            equal(gamma[axis] * gamma[other] + gamma[other] * gamma[axis],
                  sp.zeros(4), f"Clifford pair {axis} {other}")
    equal(charge.T, -charge, "charge skewness")
    equal(charge.H * charge, sp.eye(4), "charge unitarity")
    return gamma, charge


GAMMA, CHARGE = gamma_matrices()
ROTATIONS = [sp.Matrix([[1, 0, 0], [0, sp.Rational(3, 5), -sp.Rational(4, 5)],
                       [0, sp.Rational(4, 5), sp.Rational(3, 5)]]),
             sp.Matrix([[sp.Rational(5, 13), 0, sp.Rational(12, 13)],
                        [0, 1, 0], [-sp.Rational(12, 13), 0, sp.Rational(5, 13)]]),
             sp.Matrix([[0, -1, 0], [1, 0, 0], [0, 0, 1]])]
for axis, rotation in enumerate(ROTATIONS):
    equal(rotation.T * rotation, sp.eye(3), f"color orthogonality {axis}")
    equal(rotation.det(), sp.Integer(1), f"color orientation {axis}")
assert ROTATIONS[0] * ROTATIONS[1] != ROTATIONS[1] * ROTATIONS[0]

FULL_CHARGE = sp.kronecker_product(sp.eye(4), CHARGE, sp.eye(3))
MASSES = [sp.Rational(1, 2), sp.Rational(2, 3),
          sp.Rational(3, 4), sp.Rational(4, 5)]
MASS = sp.kronecker_product(sp.diag(*MASSES), sp.eye(12))


def on_edge(edge: int, phase: sp.Expr, adjoint: bool = False) -> sp.Matrix:
    """The complete covariant shift contribution on one temporal edge."""
    start, finish = edge, (edge + 1) % 4
    sites = sp.zeros(4)
    rotation = ROTATIONS[edge % 3]
    if adjoint:
        sites[finish, start] = 1
        return sp.kronecker_product(sites, sp.eye(4), rotation.T) / phase
    sites[start, finish] = 1
    return phase * sp.kronecker_product(sites, sp.eye(4), rotation)


def fixture(first_phase: sp.Expr, second_phase: sp.Expr = sp.Integer(1)
            ) -> tuple[sp.Matrix, sp.Matrix, sp.Matrix, sp.Matrix]:
    """Cuts are edges 3->0 and 1->2; phases are unit scalars 1, -1, i."""
    identity = sp.eye(48)
    full_gamma = [sp.kronecker_product(sp.eye(4), matrix, sp.eye(3))
                  for matrix in GAMMA]
    shifts = []
    temporal = sp.zeros(48)
    temporal_back = sp.zeros(48)
    for edge in range(4):
        phase = first_phase if edge == 3 else second_phase if edge == 1 else 1
        temporal += on_edge(edge, phase)
        temporal_back += on_edge(edge, phase, True)
    shifts.append((temporal, temporal_back))
    for axis in range(3):
        spatial = sp.kronecker_product(sp.eye(4), sp.eye(4), ROTATIONS[axis])
        shifts.append((spatial, spatial.T))
    matrix = MASS + 4 * identity
    scalar_form = sp.zeros(48)
    for axis, (forward, backward) in enumerate(shifts):
        equal(backward * forward, identity, f"unitary shift {axis}")
        matrix -= ((identity - full_gamma[axis]) * forward
                   + (identity + full_gamma[axis]) * backward) / 2
        scalar_form += (identity - backward) * (identity - forward) / 2
    equal((matrix + matrix.H) / 2, MASS + scalar_form,
          "complete Wilson Hermitian factorization")

    def derivative(edge: int, phase: sp.Expr, order: int) -> sp.Matrix:
        return -((identity - full_gamma[0]) * sp.I ** order
                 * on_edge(edge, phase)
                 + (identity + full_gamma[0]) * (-sp.I) ** order
                 * on_edge(edge, phase, True)) / 2

    return (matrix, derivative(3, first_phase, 1),
            derivative(3, first_phase, 2), derivative(1, second_phase, 1))


def trace(matrix: sp.Matrix) -> sp.Expr:
    return sp.cancel(sp.trace(matrix))


records = []
for phase in [sp.Integer(1), sp.I]:
    matrix, first, second, far_first = fixture(phase)
    opposite, _, _, _ = fixture(sp.conjugate(phase))
    equal(matrix.T * FULL_CHARGE, FULL_CHARGE * opposite,
          f"complete charge transposition at phase {phase}")
    moved, _, _, _ = fixture(sp.Integer(1), phase)
    site_change = sp.kronecker_product(sp.diag(1, 1, 1 / phase, 1 / phase),
                                      sp.eye(12))
    equal(site_change * matrix * site_change.H, moved,
          f"moving a full phase between separated cuts {phase}")
    inverse = matrix.inv(method="DM")
    equal(matrix * inverse, sp.eye(48), f"full inverse at phase {phase}")
    first_reading = trace(inverse * first)
    if phase == 1:
        equal(first_reading, sp.Integer(0), "zero first determinant derivative")
    ordinary_second = trace(inverse * second - inverse * first * inverse * first)
    separated_second = -trace(inverse * first * inverse * far_first)
    equal(ordinary_second, separated_second,
          f"two-cut mixed determinant derivative at phase {phase}")
    records.append({
        "first_phase": str(phase),
        "matrix_dimension": 48,
        "full_inverse_verified": True,
        "charge_transposition_verified": True,
        "seam_similarity_verified": True,
        "first_log_determinant_derivative": str(first_reading),
        "two_second_derivatives_equal": True,
        "second_log_determinant_derivative": str(ordinary_second),
    })

receipt = {
    "input_main": INPUT_MAIN,
    "arithmetic": "exact Gaussian rational arithmetic in SymPy",
    "fixture": "four temporal sites, complete four-spinor and adjoint three-color field",
    "site_masses": [str(mass) for mass in MASSES],
    "noncommuting_color_links_retained": True,
    "records": records,
    "scope": "finite determinant, seam, charge and Wilson-form identities only",
    "not_checked": ["rare-tile probability", "chessboard estimates",
                    "ultraviolet uniformity", "physical critical mass"],
}
output = HERE / "wilson_uncapped_current_products_checks_dec12.json"
output.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
print("Exact full-spinor two-cut determinant checks passed for both phase fixtures.")
print(output.name)
