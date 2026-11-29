#!/usr/bin/env python3
"""Exact finite checks for the actual signed separated-current functional.

Human operator: Li Botao. Author: GPT-6 Astra Pro, /root/connected_entropy.
Input: 2ba2f6970e4f4ab87f25911f5f1dcb94287b9151.
These checks do not evaluate the original compact gauge integral or certify
the missing native electric Ward pairing. No source or state is truncated.
"""

from pathlib import Path
import hashlib
import json
import platform
import sympy as s


def assert_matrix_zero(matrix):
    assert all(s.simplify(value) == 0 for value in matrix)


def all_coefficients_nonnegative(polynomial, variable):
    assert all(value >= 0 for value in s.Poly(s.expand(polynomial), variable).all_coeffs())


def main():
    checks = []
    imaginary = s.I
    sigma = (
        s.Matrix([[0, 1], [1, 0]]),
        s.Matrix([[0, -imaginary], [imaginary, 0]]),
        s.Matrix([[1, 0], [0, -1]]),
    )
    identity2 = s.eye(2)
    identity4 = s.eye(4)
    x = s.symbols("x", positive=True)

    # Every original oriented clover leaf, for both plateau signs.
    link1 = (x * identity2 + imaginary * sigma[0]) / s.sqrt(x * x + 1)
    inverse1 = (x * identity2 - imaginary * sigma[0]) / s.sqrt(x * x + 1)
    assert_matrix_zero(link1 * inverse1 - identity2)
    for sign in (1, -1):
        link2 = (x * identity2 + sign * imaginary * sigma[1]) / s.sqrt(x * x + 1)
        inverse2 = (x * identity2 - sign * imaginary * sigma[1]) / s.sqrt(x * x + 1)
        assert_matrix_zero(link2 * inverse2 - identity2)
        leaves = (
            link1 * link2 * inverse1 * inverse2,
            link2 * inverse1 * inverse2 * link1,
            inverse1 * inverse2 * link1 * link2,
            inverse2 * link1 * link2 * inverse1,
        )
        clover = s.zeros(2)
        for leaf in leaves:
            clover += leaf - leaf.conjugate().T
        clover /= 8
        assert_matrix_zero(clover - sign * (4 * x * x / (x * x + 1) ** 2) * (-imaginary * sigma[2] / 2))
        # Temporal leaves at either plateau are all exactly identity.
        for leaf in (link1 * inverse1, inverse1 * link1, link2 * inverse2, inverse2 * link2):
            assert_matrix_zero(leaf - identity2)
        # The exact full adjoint rotation distance is 2/sqrt(x^2+1).
        rotation = s.Matrix(3, 3, lambda a, b: s.simplify(s.trace(sigma[a] * link2 * sigma[b] * inverse2) / 2))
        assert_matrix_zero(rotation.T * rotation - s.eye(3))
        eigenvalue = s.symbols("eigenvalue")
        distance_squared = (rotation - s.eye(3)).T * (rotation - s.eye(3))
        assert s.factor(distance_squared.charpoly(eigenvalue).as_expr() - eigenvalue * (eigenvalue - 4 / (x * x + 1)) ** 2) == 0
    checks.append({"name": "complete_clover_and_adjoint_link_distance", "result": "passed", "orientations_per_sign": 4, "plateau_signs": 2})

    gamma0 = s.diag(1, 1, -1, -1)
    gamma = [gamma0]
    for pauli in sigma:
        gamma.append(s.BlockMatrix([[s.zeros(2), imaginary * pauli], [-imaginary * pauli, s.zeros(2)]]).as_explicit())
    for mu in range(4):
        assert_matrix_zero(gamma[mu].conjugate().T - gamma[mu])
        for nu in range(4):
            assert_matrix_zero(gamma[mu] * gamma[nu] + gamma[nu] * gamma[mu] - (2 if mu == nu else 0) * identity4)
    charge = gamma[0] * gamma[2]
    gamma5 = gamma[0] * gamma[1] * gamma[2] * gamma[3]
    assert_matrix_zero(charge.T + charge)
    assert_matrix_zero(charge * charge + identity4)
    assert_matrix_zero((gamma5 * charge).T * charge * (gamma5 * charge) - charge)
    for matrix in gamma:
        assert_matrix_zero((gamma5 * charge) * matrix.conjugate() * (gamma5 * charge).inv() - matrix)
    magnetic = gamma[1] * gamma[2]
    assert_matrix_zero(magnetic.T * charge + charge * magnetic)
    assert_matrix_zero(gamma0 * magnetic - magnetic * gamma0)
    assert_matrix_zero(magnetic * magnetic + identity4)
    covariance = gamma0 * charge.inv() / 2
    assert s.trace(charge * gamma0 * magnetic * covariance * magnetic.T) == 2
    assert s.trace(charge * gamma0 * (-magnetic) * covariance * magnetic.T) == -2
    # Full spinor trace error is bounded by four times the operator error.
    assert 4 * s.Rational(18, 575) == s.Rational(72, 575)
    checks.append({"name": "complete_clifford_majorana_and_readout", "result": "passed", "spinor_outputs": 4, "magnetic_readouts": [2, -2]})

    # Exact free temporal inverse with the original antiperiodic seam.
    # All four spinors and all three adjoint colors are included.
    temporal_periods = []
    for period in (36, 39):
        shift = s.MutableSparseMatrix(period, period, {})
        for row in range(period):
            shift[row, (row + 1) % period] = -1 if row == period - 1 else 1
        assert_matrix_zero(shift ** period + s.eye(period))
        matrix = s.kronecker_product(s.eye(period), s.eye(12))
        matrix -= s.kronecker_product(shift, s.kronecker_product((identity4 - gamma0) / 2, s.eye(3)))
        matrix -= s.kronecker_product(shift.T, s.kronecker_product((identity4 + gamma0) / 2, s.eye(3)))
        inverse_entries = {}
        for row_time in range(period):
            for col_time in range(period):
                for spinor in range(4):
                    coefficient = s.Rational(1, 2) if row_time == col_time else s.Rational(1, 2) * s.sign(row_time - col_time) * gamma0[spinor, spinor]
                    for color in range(3):
                        row = 12 * row_time + 3 * spinor + color
                        col = 12 * col_time + 3 * spinor + color
                        inverse_entries[(row, col)] = coefficient
        inverse = s.SparseMatrix(12 * period, 12 * period, inverse_entries)
        assert_matrix_zero(matrix * inverse - s.eye(12 * period))
        assert_matrix_zero(inverse * matrix - s.eye(12 * period))
        separation = period // 3
        assert_matrix_zero(inverse[12 * separation:12 * (separation + 1), 0:12] - s.kronecker_product(gamma0 / 2, s.eye(3)))
        temporal_periods.append({"N": period, "t": separation, "full_temporal_spin_color_dimension": 12 * period})
    # Algebra of the full free singular value, all four momenta retained.
    momenta = s.symbols("a0:4", nonnegative=True)
    singular_square = sum(momenta) ** 2 + sum(2 * a - a * a for a in momenta)
    claimed = 2 * sum(momenta) + 2 * sum(momenta[mu] * momenta[nu] for mu in range(4) for nu in range(mu + 1, 4))
    assert s.expand(singular_square - claimed) == 0
    assert all(value >= 0 for value in s.Poly(singular_square - 2 * momenta[0], *momenta).coeffs())
    checks.append({"name": "both_thermal_images_and_full_free_gap", "result": "passed", "periods": temporal_periods, "all_four_momenta_in_gap_identity": True})

    period = s.symbols("N", positive=True, integer=True)
    offset = s.symbols("offset", nonnegative=True)
    curvature = 16384 * period ** 4 / (4096 * period ** 4 + 1) ** 2
    radius = 4 / (4096 * period ** 4 + 1) ** 2
    assert s.simplify(curvature - (4 * x * x / (x * x + 1) ** 2).subs(x, 64 * period ** 2)) == 0
    assert s.simplify(radius - curvature / (4096 * period ** 4)) == 0
    assert s.simplify(1 - curvature - (4096 * period ** 4 - 1) ** 2 / (4096 * period ** 4 + 1) ** 2) == 0
    inverse_remainder = s.simplify((1 / (8 * period ** 2)) / ((2 / period) * (2 / period - 1 / (8 * period ** 2))))
    assert s.simplify(inverse_remainder - 1 / (32 - 2 / period)) == 0
    assert s.simplify(s.Rational(18, 575) - inverse_remainder - (period - 36) / (1150 * (16 * period - 1))) == 0
    assert 2 - s.Rational(72, 575) == s.Rational(1078, 575)
    assert 2 + s.Rational(72, 575) == s.Rational(1222, 575)
    for numerator in (
        (4096 * period ** 4 + 1) ** 2 - 128 * period,
        4096 * period ** 4 - 48,
        period - s.Rational(1, 8),
    ):
        all_coefficients_nonnegative(numerator.subs(period, offset + 36), offset)
    assert 4 * (48 + 192) == 960
    assert 4 * 64 == 256
    assert s.Rational(960 + 256, 4096) == s.Rational(19, 64)
    assert s.Rational(1078, 575) - s.Rational(19, 64) == s.Rational(58067, 36800)
    assert s.Rational(58067, 36800) - s.Rational(3, 2) == s.Rational(2867, 36800)
    checks.append({"name": "exact_inverse_neighborhood_and_sign_margins", "result": "passed", "inverse_error": "18/575", "readout_error": "72/575", "full_neighborhood_error": "19/64", "remaining_sign_margin": "58067/36800 > 3/2"})

    result = {
        "input_commit": "2ba2f6970e4f4ab87f25911f5f1dcb94287b9151",
        "author": "GPT-6 Astra Pro, /root/connected_entropy",
        "human_operator": "Li Botao",
        "python": platform.python_version(),
        "sympy": s.__version__,
        "exact_check_groups": len(checks),
        "checks": checks,
        "actual_compact_gauge_integral_evaluated": False,
        "native_electric_ward_pairing_bound_proved": False,
        "score_increment": "0",
        "scope": "Exact finite algebra and constants for the written full-period conditional sign theorem and its actual signed-functional consequence; not formal proof-kernel certification.",
    }
    destination = Path(__file__).with_name("actual_signed_current_functional_checks.json")
    destination.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
