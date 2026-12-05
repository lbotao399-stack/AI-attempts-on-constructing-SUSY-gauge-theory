#!/usr/bin/env python3
"""Exact controls for the local-mass source and contact identity.

All arithmetic is rational or Gaussian rational. The 24-coordinate controls
retain four donor spins, three colours and two site labels. These are algebra
fixtures, not full gauge configurations. An additional eight-coordinate
fixture checks all 256 source slots, including every odd zero coefficient,
by unsquared Pfaffians. The analytic gauge-domain and locality assertions
belong to local_mass_spurion_full_sources.md.
"""

import importlib.util
import itertools
from pathlib import Path

import sympy as sp


HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("literal_overlap", HERE / "verify_overlap.py")
literal_overlap = importlib.util.module_from_spec(spec)
spec.loader.exec_module(literal_overlap)


def exact_pfaffian(matrix):
    """Skew elimination over the exact field; no determinant square root."""
    matrix = sp.MutableDenseMatrix(matrix).applyfunc(sp.cancel)
    assert matrix.rows == matrix.cols and matrix.T == -matrix
    assert matrix.rows % 2 == 0
    result = sp.Integer(1)
    for first in range(0, matrix.rows, 2):
        pivot_index = next((j for j in range(first + 1, matrix.rows)
                            if matrix[first, j] != 0), None)
        if pivot_index is None:
            return sp.Integer(0)
        if pivot_index != first + 1:
            matrix.row_swap(first + 1, pivot_index)
            matrix.col_swap(first + 1, pivot_index)
            result = -result
        pivot = matrix[first, first + 1]
        result *= pivot
        for i in range(first + 2, matrix.rows):
            for j in range(i + 1, matrix.rows):
                matrix[i, j] = sp.cancel(matrix[i, j]
                    + (matrix[first + 1, i] * matrix[first, j]
                       - matrix[first, i] * matrix[first + 1, j]) / pivot)
                matrix[j, i] = -matrix[i, j]
    return sp.cancel(result)


def fixture(colours, singular=False):
    gamma, chir, spinj = literal_overlap.spin_matrices()
    charge = sp.kronecker_product(spinj.inv() * chir, sp.eye(2), sp.eye(colours))
    grading = sp.kronecker_product(chir, sp.eye(2), sp.eye(colours))
    real_structure = sp.kronecker_product(spinj, sp.eye(2), sp.eye(colours))
    if singular:
        rotation = sp.Matrix([[sp.Rational(3, 5), -sp.Rational(4, 5)],
                              [sp.Rational(4, 5), sp.Rational(3, 5)]])
        site = rotation * sp.diag(0, 1) * rotation.T
        operator = sp.kronecker_product(sp.eye(4), site, sp.eye(colours))
    else:
        operator = (sp.Rational(9, 25) * sp.eye(8 * colours)
                    + sp.Rational(12, 25) * sp.kronecker_product(
                        gamma[3], sp.Matrix([[0, 1], [-1, 0]]), sp.eye(colours)))
    assert operator.T * charge == charge * operator
    assert grading * operator + operator * grading == 2 * operator * grading * operator
    assert operator * real_structure == real_structure * sp.conjugate(operator)
    assert operator + operator.H == 2 * operator.H * operator
    assert sp.trace(grading * (sp.eye(operator.rows) - operator)) == 0
    return operator, charge


def matrices(operator, charge, roots):
    colours = operator.rows // 8
    root = sp.kronecker_product(sp.eye(4), sp.diag(*roots), sp.eye(colours))
    mass = sp.eye(operator.rows) - root * root
    physical = mass + root * operator * root
    doubled = (charge * (operator + mass)).row_join(charge * mass).col_join(
        (charge * mass).row_join(charge * (mass - sp.eye(operator.rows))))
    return root, mass, physical, doubled


def full_matrix_controls():
    checks = 0
    choices = ((sp.Rational(3, 5), sp.Rational(4, 5)),
               (sp.Rational(999, 1000), sp.Rational(1001, 1000)),
               (sp.Rational(4, 3), sp.Rational(7, 6)),
               (sp.Rational(1, 2) + sp.I / 3, sp.Rational(2, 3) - sp.I / 5))
    for singular, roots in itertools.product((False, True), choices):
        operator, charge = fixture(3, singular)
        root, mass, physical, doubled = matrices(operator, charge, roots)
        identity = sp.eye(operator.rows)
        zero = sp.zeros(operator.rows)
        lower_inverse = (charge * (mass - identity)).inv()
        triangular = identity.row_join(zero).col_join(
            (-lower_inverse * charge * mass).row_join(identity))
        schur = charge * (operator + mass * (identity - mass).inv())
        expected = sp.diag(schur, charge * (mass - identity))
        assert (triangular.T * doubled * triangular - expected).applyfunc(sp.cancel) == sp.zeros(2 * operator.rows)
        assert (root * schur * root - charge * physical).applyfunc(sp.cancel) == zero
        assert (physical.T * charge - charge * physical).applyfunc(sp.cancel) == zero
        source = identity.row_join(identity)
        assert (source * triangular - (identity - mass).inv().row_join(identity)).applyfunc(sp.cancel) == sp.zeros(operator.rows, 2 * operator.rows)
        assert sp.cancel(exact_pfaffian(-charge * (identity - mass))
                         / exact_pfaffian(-charge) - root.det()) == 0
        assert sp.cancel(exact_pfaffian(doubled) / exact_pfaffian(-charge)
                         - exact_pfaffian(charge * physical)) == 0
        if singular:
            assert operator.det() == 0
        assert operator * mass != mass * operator
        checks += 6
    return checks


def coefficient(matrix, rows, contact):
    count = rows.rows
    if count % 2:
        return sp.Integer(0)
    augmented = matrix.row_join(-rows.T).col_join(rows.row_join(contact))
    return exact_pfaffian(augmented)


def complete_source_controls():
    checks = 0
    for singular in (False, True):
        operator, charge = fixture(1, singular)
        root, mass, physical, doubled = matrices(
            operator, charge, (sp.Rational(3, 5), sp.Rational(4, 5)))
        identity = sp.eye(operator.rows)
        original_source = identity.row_join(identity)
        physical_source = root.inv()
        contact = -charge.inv() * (identity - mass).inv()
        for mask in range(1 << operator.rows):
            keep = [j for j in range(operator.rows) if mask & (1 << j)]
            left_rows = original_source.extract(keep, range(2 * operator.rows))
            right_rows = physical_source.extract(keep, range(operator.rows))
            left = coefficient(doubled, left_rows, sp.zeros(len(keep))) / exact_pfaffian(-charge)
            right = coefficient(charge * physical, right_rows, contact.extract(keep, keep))
            assert sp.cancel(left - right) == 0, (singular, mask)
            checks += 1
    return checks


def derivative_and_domain_controls():
    operator, charge = fixture(1)
    first_site = sp.kronecker_product(sp.eye(4), sp.diag(1, 0))
    # The complete skew coefficient of the local insertion is the
    # symmetrized derivative; this checks equality after Grassmann skewing.
    derivative = first_site - (first_site * operator + operator * first_site) / 2
    ordered = charge * first_site * (sp.eye(operator.rows) - operator)
    assert charge * derivative == (ordered - ordered.T) / 2
    assert (sp.eye(operator.rows) - first_site
            - ((sp.eye(operator.rows) - first_site) * operator
               + operator * (sp.eye(operator.rows) - first_site)) / 2
            + derivative) == sp.eye(operator.rows) - operator
    radius = sp.Rational(1, 1248)
    assert 3 * radius + radius**2 <= 4 * radius == sp.Rational(1, 312)
    assert sp.Rational(156) / (1 - sp.Rational(156, 312)) == 312
    assert 2 / radius == 2496
    for size in (2, 4, 6, 8):
        raw = sp.Matrix(size, size, lambda i, j: (i + 2*j + 1) if i < j else
                        -(j + 2*i + 1) if i > j else 0)
        assert sp.expand(exact_pfaffian(raw) - literal_overlap.symbolic_pfaffian(raw)) == 0
    return 9


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must remain enabled.")
    matrix_count = full_matrix_controls()
    source_count = complete_source_controls()
    derivative_count = derivative_and_domain_controls()
    print(f"{matrix_count} full-spin/colour matrix controls; "
          f"{source_count} complete source slots; "
          f"{derivative_count} derivative/domain/Pfaffian controls passed.")
