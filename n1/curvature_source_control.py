"""Exact algebra and negative controls for sourced curvature insertions.

The full-Haar estimates are proved in curvature_source_control.md.
All matrices here are explicitly finite quaternionic or singular-value
controls.  None is substituted for the original fluctuating gauge law.
Arithmetic is rational (with the exact imaginary unit), without a
floating-point singular cutoff or a massless fine-Dirac gap assumption.
"""

from fractions import Fraction
from itertools import combinations
from pathlib import Path
import importlib.util

from sympy import (
    I,
    Matrix,
    Rational,
    diag,
    eye,
    kronecker_product,
    simplify,
    symbols,
    zeros,
)


def load_sibling(name):
    spec = importlib.util.spec_from_file_location(
        name, Path(__file__).with_name(name + ".py")
    )
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


pfaffian = load_sibling("quantum_solver_certificates").pfaffian


def equal_matrix(left, right):
    assert left.shape == right.shape
    assert (left - right).applyfunc(simplify) == zeros(*left.shape)


def doubled_border(charge, inverse, source_mass, rows, phase=I, placement=1):
    """B=I control; placement 1 couples sources to the second site block."""
    n = charge.rows
    cross = inverse * charge.inv() * rows.T
    source = rows * inverse * charge.inv() * rows.T
    body = Matrix.vstack(
        Matrix.hstack(charge * (2 * eye(n) - source_mass), eye(n)),
        Matrix.hstack(-eye(n), -inverse * charge.inv()),
    )
    coupling = (
        Matrix.vstack(zeros(n, rows.rows), phase * cross)
        if placement == 1
        else Matrix.vstack(phase * cross, zeros(n, rows.rows))
    )
    matrix = Matrix.vstack(
        Matrix.hstack(body, coupling),
        Matrix.hstack(-coupling.T, source),
    )
    equal_matrix(matrix.T, -matrix)
    return matrix


def doubled_ratio(charge, inverse, source_mass, rows, **kwargs):
    n = charge.rows
    reference = Matrix.vstack(
        Matrix.hstack(zeros(n), eye(n)),
        Matrix.hstack(-eye(n), zeros(n)),
    )
    return simplify(
        pfaffian(doubled_border(charge, inverse, source_mass, rows, **kwargs))
        / pfaffian(reference)
    )


def floor_error_certificate(site_dimension, source_pairs, gap_bound, row_bound, floor):
    """Generic even site dimension n: doubled border has n+k skew pairs."""
    assert site_dimension >= 2 and site_dimension % 2 == 0
    assert source_pairs >= 0
    gap_bound, row_bound, floor = map(Fraction, (gap_bound, row_bound, floor))
    assert gap_bound >= 1 and row_bound >= 0 and 0 <= floor <= 1
    pairs = site_dimension + source_pairs
    return (
        floor
        * max(Fraction(1), row_bound) ** (2 * source_pairs)
        * pairs
        * (4 * gap_bound) ** (pairs - 1)
    )


def quaternionic_control():
    skew = Matrix([[0, 1], [-1, 0]])
    charge = diag(skew, -skew)
    gamma5 = diag(1, 1, -1, -1)
    q = eye(2) / 3 + skew / 5
    fine = Matrix.vstack(
        Matrix.hstack(zeros(2), q),
        Matrix.hstack(-q.T, zeros(2)),
    )
    inverse = (fine + 2 * eye(4)).inv()
    equal_matrix(fine.H, -fine)
    equal_matrix(fine.T * charge, charge * fine)
    equal_matrix(fine * gamma5, -gamma5 * fine)
    equal_matrix(inverse.T, charge * inverse * charge.inv())
    equal_matrix(inverse.H * inverse, Rational(225, 934) * eye(4))
    return charge, fine, inverse


def check_woodbury_and_order():
    charge, fine, inverse = quaternionic_control()
    source_mass = diag(Rational(1, 4), Rational(1, 4), Rational(1, 7), Rational(1, 7))
    site = 2 * eye(4) - 4 * inverse
    actual = fine + source_mass
    site_source = site + (eye(4) - site / 2) * source_mass
    complement = 2 * eye(4) - source_mass
    correct = inverse + 2 * inverse * complement * site_source.inv() * inverse
    swapped = inverse + 2 * inverse * site_source.inv() * complement * inverse
    equal_matrix(correct, actual.inv())
    equal_matrix(
        eye(4) - inverse * complement,
        site_source / 2,
    )
    assert site * source_mass != source_mass * site
    assert (charge * site_source).T != -charge * site_source
    wrong_residual = (actual * swapped - eye(4)).applyfunc(simplify)
    assert wrong_residual != zeros(4)
    print(
        "Ordered sourced Woodbury identity exact; swapped-order residual[0,0] =",
        wrong_residual[0, 0],
        ". C times the sourced site matrix is not skew.",
    )


def check_all_even_source_minors():
    charge, fine, inverse = quaternionic_control()
    source_masses = [
        diag(Rational(1, 4), Rational(1, 4), Rational(1, 7), Rational(1, 7)),
        diag(Rational(1, 3), Rational(1, 3), 0, 0),
        zeros(4),
        2 * eye(4),
    ]
    checked = 0
    for source_mass in source_masses:
        fine_source = fine + source_mass
        body = pfaffian(charge * fine_source) / pfaffian(charge * (fine + 2 * eye(4)))
        assert 0 < body <= 1
        site = 2 * eye(4) - 4 * inverse
        site_source = site + (eye(4) - site / 2) * source_mass
        assert simplify(body**2 - (site_source / 2).det()) == 0
        for size in (0, 2, 4):
            for indices in combinations(range(4), size):
                rows = eye(4)[list(indices), :] if size else zeros(0, 4)
                expected = body * pfaffian(rows * fine_source.inv() * charge.inv() * rows.T)
                actual = doubled_ratio(charge, inverse, source_mass, rows)
                assert simplify(actual - expected) == 0
                checked += 1

    source_mass = source_masses[0]
    rows = eye(4)[[0, 2], :]
    actual = doubled_ratio(charge, inverse, source_mass, rows)
    reversed_actual = doubled_ratio(charge, inverse, source_mass, rows[[1, 0], :])
    assert reversed_actual == -actual
    no_imaginary = doubled_ratio(charge, inverse, source_mass, rows, phase=1)
    wrong_block = doubled_ratio(charge, inverse, source_mass, rows, placement=0)
    assert no_imaginary != actual
    assert wrong_block != actual
    print("Doubled Pfaffian:", checked, "even-source minors exact; ordered two-source value =", actual)
    print(
        "Negative controls: removing i changes the value by",
        simplify(no_imaginary - actual),
        "; coupling to the first block changes it by",
        simplify(wrong_block - actual),
        ".",
    )


def check_saturated_kernel_and_floor():
    charge, _, _ = quaternionic_control()
    inverse = eye(4) / 2
    source_mass = diag(Rational(1, 3), Rational(1, 3), 0, 0)
    saturated_rows = eye(4)[[2, 3], :]
    mixed_rows = eye(4)[[0, 2], :]
    assert doubled_ratio(charge, inverse, source_mass, zeros(0, 4)) == 0
    assert doubled_ratio(charge, inverse, source_mass, saturated_rows) == Rational(1, 12)
    assert doubled_ratio(charge, inverse, source_mass, mixed_rows) == 0

    floor = symbols("delta", positive=True)
    lifted = source_mass + floor * eye(4)
    body = doubled_ratio(charge, inverse, lifted, zeros(0, 4))
    wick = pfaffian(saturated_rows * lifted.inv() * charge.inv() * saturated_rows.T)
    numerator = doubled_ratio(charge, inverse, lifted, saturated_rows)
    full_numerator = doubled_ratio(charge, inverse, lifted, eye(4))
    assert simplify(body - (Rational(1, 3) + floor) * floor / 4) == 0
    assert simplify(wick - 1 / floor) == 0
    assert simplify(numerator - (Rational(1, 3) + floor) / 4) == 0
    assert full_numerator == -Rational(1, 4)
    assert numerator.subs(floor, 0) == Rational(1, 12)

    for floor_value in (Rational(1, 1000), Rational(1, 20), Rational(1, 2), 1):
        actual_error = abs(numerator.subs(floor, floor_value) - Rational(1, 12))
        bound = floor_error_certificate(4, 1, 1, 1, floor_value)
        assert actual_error <= Rational(bound)
        body_error = abs(body.subs(floor, floor_value))
        assert body_error <= Rational(floor_error_certificate(4, 0, 1, 0, floor_value))

    # The fixed auxiliary inverse is bounded while the physical source inverse diverges.
    assert inverse[2, 2] == Rational(1, 2)
    assert lifted.inv()[2, 2].subs(floor, Rational(1, 1000)) == 1000
    print(
        "Kernel control: zero body, saturated two-source coefficient 1/12;",
        "positive-floor numerator =",
        numerator,
        "; four-source coefficient =",
        full_numerator,
        ".",
    )
    print("Floor certificates exact; the lifted physical inverse reaches 1000 while G has norm 1/2.")


def check_source_reality_restriction():
    charge, _, _ = quaternionic_control()
    gamma5 = diag(1, 1, -1, -1)
    fine = Matrix.vstack(
        Matrix.hstack(zeros(2), eye(2)),
        Matrix.hstack(-eye(2), zeros(2)),
    )
    source_mass = eye(4) + I * fine / 2
    equal_matrix(source_mass.H, source_mass)
    equal_matrix(source_mass.T * charge, charge * source_mass)
    assert source_mass.eigenvals() == {Rational(1, 2): 2, Rational(3, 2): 2}
    assert source_mass * gamma5 != gamma5 * source_mass
    oriented = simplify(
        pfaffian(charge * (fine + source_mass))
        / pfaffian(charge * (fine + 2 * eye(4)))
    )
    assert oriented == Rational(7, 20) + I / 5
    assert oriented != abs(oriented)
    assert doubled_ratio(
        charge, (fine + 2 * eye(4)).inv(), source_mass, zeros(0, 4)
    ) == oriented
    print(
        "Excluded source: Hermitian positive and C-compatible, but not chiral;",
        "its oriented weight =",
        oriented,
        "is not a probability density.",
    )


def check_strict_singular_projection():
    rotation_left = Matrix([[Rational(3, 5), -Rational(4, 5)], [Rational(4, 5), Rational(3, 5)]])
    rotation_right = Matrix([[Rational(5, 13), -Rational(12, 13)], [Rational(12, 13), Rational(5, 13)]])
    left = kronecker_product(rotation_left, eye(2))
    right = kronecker_product(eye(2), rotation_right)
    singular = diag(Rational(1, 7), Rational(1, 7), Rational(3, 5), Rational(4, 5))
    matrix = left * singular * right.T
    equal_matrix(left.T * left, eye(4))
    equal_matrix(right.T * right, eye(4))
    assert matrix * matrix.T != matrix.T * matrix

    # At j=2 the threshold equals the repeated smallest value: strict projection is zero.
    repeated_threshold_projection = zeros(4)
    assert repeated_threshold_projection.rank() == 0 <= 1

    # At j=3 retain the complete repeated pair, using left singular vectors.
    projection = left * diag(1, 1, 0, 0) * left.T
    equal_matrix(projection * projection, projection)
    equal_matrix(projection.T, projection)
    assert projection.rank() == 2
    retained = matrix.inv() * projection
    error = matrix.inv() * (eye(4) - projection)
    assert retained.rank() == 2
    equal_matrix(
        error.T * error,
        left * diag(0, 0, Rational(25, 9), Rational(25, 16)) * left.T,
    )
    wrong_projection = right * diag(1, 1, 0, 0) * right.T
    wrong_error_on_unit_vector = matrix.inv() * (eye(4) - wrong_projection) * left[:, 0]
    squared_wrong_norm = (wrong_error_on_unit_vector.T * wrong_error_on_unit_vector)[0]
    assert squared_wrong_norm > Rational(25, 9)

    permutation = eye(4)[[2, 0, 3, 1], :]
    transformed = permutation * matrix * permutation.T
    transformed_projection = permutation * projection * permutation.T
    equal_matrix(
        transformed.inv() * transformed_projection,
        permutation * retained * permutation.T,
    )

    # |det K| = 2^n p^2; verify the powered singular-value inequality rationally.
    body_squared = matrix.det() / 2**4
    j = 3
    norm_bound = 2
    threshold = Rational(3, 5)
    assert matrix.det() <= threshold**j * norm_bound ** (4 - j)
    assert threshold ** (-j) <= norm_bound ** (4 - j) / (2**4 * body_squared)
    print(
        "Strict SVD control: repeated j=2 cutoff has rank 0; j=3 has rank 2 and error norm 5/3.",
        "Wrong right-singular projector has squared error at least",
        squared_wrong_norm,
        ".",
    )


def check_sourced_measure_normalization():
    charge, _, _ = quaternionic_control()
    source_mass = diag(Rational(1, 4), Rational(1, 4), Rational(1, 7), Rational(1, 7))
    rows = eye(4)[[0, 1], :]
    base_weights, sourced_weights, insertions = [], [], []
    for q in (Rational(1, 3), Rational(2, 3)):
        fine = Matrix.vstack(
            Matrix.hstack(zeros(2), q * eye(2)),
            Matrix.hstack(-q * eye(2), zeros(2)),
        )
        denominator = pfaffian(charge * (fine + 2 * eye(4)))
        base = pfaffian(charge * fine) / denominator
        sourced = pfaffian(charge * (fine + source_mass)) / denominator
        insertion = pfaffian(rows * (fine + source_mass).inv() * charge.inv() * rows.T)
        assert 0 < base <= sourced <= 1
        base_weights.append(base)
        sourced_weights.append(sourced)
        insertions.append(insertion)

    # This deliberately finite positive two-field measure has equal reference masses.
    # It is a normalization negative control, not a replacement for Haar integration.
    base_partition = sum(base_weights) / 2
    sourced_partition = sum(sourced_weights) / 2
    sourced_average = simplify(
        sum(weight * insertion for weight, insertion in zip(sourced_weights, insertions))
        / (2 * sourced_partition)
    )
    wrong_average = simplify(
        sum(weight * insertion for weight, insertion in zip(base_weights, insertions))
        / (2 * base_partition)
    )
    inverse_moment = simplify(
        sum(weight / weight for weight in sourced_weights) / (2 * sourced_partition)
    )
    assert sourced_partition >= base_partition
    assert inverse_moment == 1 / sourced_partition
    assert inverse_moment <= 1 / base_partition
    assert sourced_average != wrong_average
    print(
        "Finite two-field measure: actual sourced current =",
        sourced_average,
        "; weighting that current by the source-free law instead gives",
        wrong_average,
        ".",
    )
    print(
        "Sourced inverse-determinant moment =",
        inverse_moment,
        "<= source-free denominator envelope",
        1 / base_partition,
        ".",
    )


def main():
    check_woodbury_and_order()
    check_all_even_source_minors()
    check_saturated_kernel_and_floor()
    check_source_reality_restriction()
    check_strict_singular_projection()
    check_sourced_measure_normalization()
    print("PASS: exact sourced identities, kernel saturation, floor errors, covariance rank and normalization controls.")


if __name__ == "__main__":
    main()
