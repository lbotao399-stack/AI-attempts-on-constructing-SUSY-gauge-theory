#!/usr/bin/env python3
"""Exact finite checks for adaptive_full_circle_normalization.md.

The fixtures retain four spin and three adjoint-colour coordinates per
fine/row cell. They are full-matrix algebra checks, not physical gauge
configurations or a bound on the interacting original-Z0 integral.
"""

from fractions import Fraction
import importlib.util
import itertools
import json
from pathlib import Path

import sympy as sp


HERE = Path(__file__).resolve().parent
SPEC = importlib.util.spec_from_file_location(
    "adaptive_circle_fixture", HERE / "check_local_mass_spurion.py")
FIXTURE = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(FIXTURE)


def pfaffian(matrix):
    """Rational skew elimination, with no determinant-square-root choice."""
    n = matrix.rows
    assert matrix.cols == n
    if n % 2:
        return sp.Integer(0)
    assert matrix.T == -matrix
    values = [[Fraction(matrix[i, j]) for j in range(n)] for i in range(n)]
    result = Fraction(1)
    for first in range(0, n, 2):
        other = next((j for j in range(first + 1, n)
                      if values[first][j]), None)
        if other is None:
            return sp.Integer(0)
        if other != first + 1:
            values[first + 1], values[other] = values[other], values[first + 1]
            for row in values:
                row[first + 1], row[other] = row[other], row[first + 1]
            result = -result
        pivot = values[first][first + 1]
        result *= pivot
        for i in range(first + 2, n):
            if not values[first][i] and not values[first + 1][i]:
                continue
            for j in range(i + 1, n):
                numerator = (values[first + 1][i] * values[first][j]
                             - values[first][i] * values[first + 1][j])
                if numerator:
                    values[i][j] += numerator / pivot
                    values[j][i] = -values[i][j]
    return sp.Rational(result.numerator, result.denominator)


def normalized_pfaffian(charge, matrix):
    return pfaffian(charge * matrix) / pfaffian(charge)


def main():
    counts = {
        "full_matrix_circle_charge_and_source_identities": 0,
        "noncommuting_metric_fixture_checks": 0,
        "singular_full_kernel_checks": 0,
        "explicit_auxiliary_and_terminal_orientation_checks": 0,
        "complete_physical_source_coefficients": 0,
        "nested_partition_scalar_checks": 0,
        "noncommuting_transport_blocks": 0,
        "explicit_constant_checks": 0,
    }
    q = sp.kronecker_product(sp.eye(4), sp.Matrix([[1, 0]]), sp.eye(3))
    assert q * q.T == sp.eye(12)
    B = sp.Integer(9)
    c_B, t_B = sp.Rational(4, 9), sp.Rational(1, 4)
    grading = sp.kronecker_product(sp.diag(1, 1, -1, -1), sp.eye(6))

    for singular in (False, True):
        original, charge = FIXTURE.fixture(3, singular)
        terminal_charge = q * charge * q.T
        # The finite fixture has one terminal cell, unlike the even physical
        # lattice. Its normalized Gaussian kernel therefore contains the
        # explicit factor 1/Pf(C_terminal)=-1. The intermediate/terminal
        # kernel signs cancel in the composed formula, while Pf(C_y) remains.
        terminal_orientation = pfaffian(terminal_charge)
        assert terminal_orientation == -1
        original_lift = original + t_B * q.T * q
        original_top = (c_B**6 * normalized_pfaffian(charge, original_lift)
                        / terminal_orientation)
        original_terminal = (sp.eye(12) - t_B * q * original_lift.inv() * q.T) / c_B
        assert original_top < 0
        assert (original_top * pfaffian(terminal_charge * original_terminal)
                == normalized_pfaffian(charge, original))
        reconstructed = []

        # Physical b=3, without additional rows. The congruence is scalar,
        # so the complete normalized operator is exactly 2S, over Q's full rows.
        b = sp.Integer(3)
        F = q
        lifted = original + F.T * F
        S = sp.eye(12) - F * lifted.inv() * F.T
        metric = sp.eye(12) + F * F.T
        normalized = 2 * S
        assert (S + S.T) / 2 == S.T * metric * S
        assert (normalized + normalized.T) / 2 == normalized.T * normalized
        assert normalized.T * terminal_charge == terminal_charge * normalized
        assert normalized * normalized.T == normalized.T * normalized
        scalar = normalized_pfaffian(charge, lifted) / 2**6
        assert scalar * normalized_pfaffian(terminal_charge, normalized) == normalized_pfaffian(charge, original)
        auxiliary_orientation = sp.Integer(1)
        assert (terminal_orientation / auxiliary_orientation * scalar
                * pfaffian(terminal_charge * normalized)
                == normalized_pfaffian(charge, original))
        c_h = sp.Rational(1, 3)
        source_lift = normalized + sp.Rational(2, 3) * sp.eye(12)
        top = scalar * c_h**6 * pfaffian(terminal_charge * source_lift) / auxiliary_orientation
        terminal = 3 * sp.eye(12) - 2 * source_lift.inv()
        assert top == original_top and terminal == original_terminal
        assert c_h * (1 + sp.Rational(2, 3)) == (B + 1) / (2 * B)
        assert sp.Rational(2, 3) / (1 + sp.Rational(2, 3)) == (b + 1) / (B + 1)
        reconstructed.append((top, terminal))
        counts["full_matrix_circle_charge_and_source_identities"] += 10

        # A rational, nonscalar square root with additional rows. The row
        # weights are algebra fixtures (b=41/9), not a geometric ternary block.
        # They satisfy the norm cap; all 24 row coordinates are retained.
        b = sp.Rational(41, 9)
        t_b = sp.Rational(9, 16)
        F = sp.kronecker_product(sp.eye(4), sp.diag(sp.Rational(3, 4),
                                                 sp.Rational(7, 24)), sp.eye(3))
        square_root = sp.kronecker_product(sp.eye(4), sp.diag(sp.Rational(5, 4),
                                                           sp.Rational(25, 24)), sp.eye(3))
        metric = sp.eye(24) + F * F.T
        assert square_root * square_root == metric
        lifted = original + F.T * F
        S = sp.eye(24) - F * lifted.inv() * F.T
        normalized = square_root * S * square_root
        assert S * metric != metric * S
        assert original * (F.T * F) != (F.T * F) * original
        assert (S + S.T) / 2 == S.T * metric * S
        assert (normalized + normalized.T) / 2 == normalized.T * normalized
        assert normalized.T * charge == charge * normalized
        assert normalized.T == grading * normalized * grading
        assert normalized * normalized.T == normalized.T * normalized
        assert (sp.eye(24) - 2 * normalized).T * (sp.eye(24) - 2 * normalized) == sp.eye(24)
        assert q * metric * q.T == (1 + t_b) * sp.eye(12)
        normalized_rows = sp.Rational(4, 5) * q * square_root
        assert normalized_rows * normalized_rows.T == sp.eye(12)
        assert q * F == sp.Rational(3, 4) * q
        scalar = normalized_pfaffian(charge, lifted) / square_root.det()
        assert scalar * normalized_pfaffian(charge, normalized) == normalized_pfaffian(charge, original)
        auxiliary_orientation = terminal_orientation
        assert pfaffian(charge) == 1 and auxiliary_orientation == -1
        assert (terminal_orientation / auxiliary_orientation * scalar
                * pfaffian(charge * normalized)
                == normalized_pfaffian(charge, original))
        c_h = (B - b) / (2 * B)
        physical_mean_squared = (b + 1) / (2 * B)
        strength = physical_mean_squared / c_h
        source_lift = normalized + strength * normalized_rows.T * normalized_rows
        top = scalar * c_h**6 * pfaffian(charge * source_lift) / auxiliary_orientation
        terminal = (sp.eye(12) / c_h - physical_mean_squared / c_h**2
                    * normalized_rows * source_lift.inv() * normalized_rows.T)
        assert top == original_top and terminal == original_terminal
        assert strength / (1 + strength) == (b + 1) / (B + 1)
        assert c_h * (1 + strength) == (B + 1) / (2 * B)
        reconstructed.append((top, terminal))
        assert top * pfaffian(terminal_charge * terminal) == normalized_pfaffian(charge, original)
        counts["explicit_auxiliary_and_terminal_orientation_checks"] += 6
        counts["full_matrix_circle_charge_and_source_identities"] += 16
        counts["noncommuting_metric_fixture_checks"] += 2

        if singular:
            kernel = sp.Matrix.hstack(*original.nullspace())
            transformed_kernel = square_root.inv() * F * kernel
            assert normalized * transformed_kernel == sp.zeros(24, 12)
            assert lifted.inv() * F.T * square_root * transformed_kernel == kernel
            assert original.rank() == normalized.rank() == 12
            assert transformed_kernel.rank() == 12
            assert normalized_pfaffian(charge, normalized) == 0
            assert (transformed_kernel.T * transformed_kernel
                    - kernel.T * kernel / (60 * b**2)).is_positive_semidefinite
            assert (sp.Rational(8, 15) * kernel.T * kernel
                    - transformed_kernel.T * transformed_kernel).is_positive_semidefinite
            counts["singular_full_kernel_checks"] += 7
        else:
            skew = normalized_rows * (normalized.inv() - sp.eye(24)) * normalized_rows.T
            expected = sp.Rational(2) / (b + 1) * q * (original.inv() - sp.eye(24)) * q.T
            assert skew == expected
            counts["full_matrix_circle_charge_and_source_identities"] += 1

        # Independently evaluate every coefficient of the complete 12-row
        # physical polynomial from the original 24-variable fine Gaussian.
        # This includes all 2048 even subsets and all vanishing odd subsets.
        cross = -sp.Rational(3, 4) * q.T * terminal_charge
        for mask in range(1 << 12):
            keep = [j for j in range(12) if mask & (1 << j)]
            if len(keep) % 2:
                direct = sp.Integer(0)
            else:
                fine_cross = cross[:, keep]
                lower = (terminal_charge / c_B).extract(keep, keep)
                full = (charge * original_lift).row_join(fine_cross).col_join(
                    (-fine_cross.T).row_join(lower))
                direct = c_B**6 * pfaffian(full) / (pfaffian(charge) * terminal_orientation)
            for top, terminal in reconstructed:
                value = top * pfaffian((terminal_charge * terminal).extract(keep, keep))
                assert direct == value, (singular, mask)
                counts["complete_physical_source_coefficients"] += 1

    # Exact full-spin/colour transport blocks for the adaptive cell metric.
    # Two rational rotations with different axes are deliberately noncommuting.
    first = sp.Matrix([[1, 0, 0], [0, sp.Rational(3, 5), -sp.Rational(4, 5)],
                       [0, sp.Rational(4, 5), sp.Rational(3, 5)]])
    second = sp.Matrix([[sp.Rational(5, 13), 0, sp.Rational(12, 13)], [0, 1, 0],
                        [-sp.Rational(12, 13), 0, sp.Rational(5, 13)]])
    assert first * second != second * first
    transports = [sp.kronecker_product(sp.eye(4), m)
                  for m in (first, second, first * second, second * first)]
    partitions = [(3, [1] * 81), (9, [3] * 81),
                  (9, [3] * 80 + [1] * 81),
                  (27, [9] * 80 + [3] * 80 + [1] * 81)]
    expected_brackets = [sp.Rational(15, 8), sp.Rational(319, 256),
                         sp.Rational(3229, 2592), None]
    for (b, sides), expected in zip(partitions, expected_brackets):
        assert sum(a**4 for a in sides) == b**4
        t_b = sp.Rational(2, b - 1)
        schur = (1 + t_b) * sp.eye(12)
        product_diagonal = sp.Integer(1)
        for index, a in enumerate(sides):
            transport = transports[index % len(transports)]
            assert transport * transport.T == sp.eye(12)
            # Squaring the original-to-additional coefficient cancels sqrt(7)
            # and sqrt(t_b); the full spin/colour Schur summand remains exact.
            schur -= (t_b * sp.Rational(a**4, b**4 * (7*a*a + 1))
                      * transport * transport.T)
            product_diagonal *= 1 + sp.Rational(1, 7*a*a)
            counts["noncommuting_transport_blocks"] += 1
        bracket = 1 + t_b - t_b / b**4 * sum(
            (sp.Rational(a**4, 7*a*a + 1) for a in sides), sp.Integer(0))
        assert schur == bracket * sp.eye(12)
        assert 1 + sp.Rational(7, 8) * t_b <= bracket <= 1 + t_b
        assert product_diagonal**12 * schur.det() == (product_diagonal * bracket)**12
        if expected is not None:
            assert bracket == expected
        counts["nested_partition_scalar_checks"] += 4

    assert sp.Rational(7, 15) / 28 == sp.Rational(1, 60)
    assert sp.Rational(8, 7) / (1 + sp.Rational(8, 7)) == sp.Rational(8, 15)
    assert 56 * sp.Rational(8, 7) * sp.Rational(15, 7) == sp.Rational(960, 7)
    assert sp.Rational(49, 576) <= sp.Rational(1, 7)
    counts["explicit_constant_checks"] = 4
    print(json.dumps(counts, indent=2))
    print("PASS: complete adaptive-circle algebra and original physical source coefficients")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must remain enabled.")
    main()
