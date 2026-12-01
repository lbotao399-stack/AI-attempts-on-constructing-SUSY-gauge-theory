"""Exact residual-to-quantum-error certificates through physical Dirac kernels.

The full-measure theorem is in quantum_solver_certificates.md.  Matrix
replays below include the existing reduced SU(2) Schur block; the small
normalization diagnostic is explicitly a finite positive control measure.
No floating-point singular value or massless Dirac-gap assumption is used.
"""

from fractions import Fraction
import importlib.util
from pathlib import Path

from sympy import I, Matrix, Rational, expand, eye, kronecker_product, symbols, zeros
from sympy.physics.matrices import msigma


def load_sibling(name):
    spec = importlib.util.spec_from_file_location(name, Path(__file__).with_name(name + ".py"))
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


_pfaffian = load_sibling("reduced_quantum_error").pfaffian


def pfaffian(matrix):
    return _pfaffian(matrix.applyfunc(expand))


def pfaffian_error(pair_count, operator_bound, operator_error):
    """For two skew 2n matrices, ||K||<=R and ||K'-K||<=e."""
    assert isinstance(pair_count, int) and pair_count >= 1
    operator_bound, operator_error = map(Fraction, (operator_bound, operator_error))
    assert operator_bound >= 0 and operator_error >= 0
    return pair_count * (operator_bound + operator_error) ** (pair_count - 1) * operator_error


def body_error(site_count, gap_bound, residual):
    """Absolute error of Pf(C D_in)/Pf(2 C), after positive modulus."""
    assert isinstance(site_count, int) and site_count >= 1
    gap_bound, residual = map(Fraction, (gap_bound, residual))
    assert gap_bound >= 1 and residual >= 0
    return pfaffian_error(6 * site_count, 2, 4 * gap_bound * residual) / 2 ** (6 * site_count)


def source_bound(site_count, pair_count, gap_bound, source_norm):
    assert isinstance(site_count, int) and site_count >= 1
    assert isinstance(pair_count, int) and pair_count >= 0
    gap_bound, source_norm = map(Fraction, (gap_bound, source_norm))
    assert gap_bound >= 1 and source_norm >= 0
    row_scale = 2 * gap_bound * max(Fraction(1), source_norm)
    return row_scale ** (2 * pair_count) * Fraction(3 ** (6 * site_count + pair_count), 2 ** (6 * site_count))


def source_error(site_count, pair_count, gap_bound, source_norm, residual):
    assert isinstance(site_count, int) and site_count >= 1
    assert isinstance(pair_count, int) and pair_count >= 0
    gap_bound, source_norm, residual = map(Fraction, (gap_bound, source_norm, residual))
    assert gap_bound >= 1 and source_norm >= 0 and residual >= 0
    row_scale = 2 * gap_bound * max(Fraction(1), source_norm)
    return row_scale ** (2 * pair_count) * pfaffian_error(
        6 * site_count + pair_count, 3, 5 * gap_bound * residual
    ) / 2 ** (6 * site_count)


def normalized_error(approximate_Z, Z_error, approximate_ratio_abs, numerator_error):
    """A posteriori normalized error, including any certified quadrature errors."""
    approximate_Z, Z_error, approximate_ratio_abs, numerator_error = map(
        Fraction, (approximate_Z, Z_error, approximate_ratio_abs, numerator_error)
    )
    assert approximate_Z > Z_error >= 0, "No certified positive denominator"
    assert approximate_ratio_abs >= 0 and numerator_error >= 0
    return (numerator_error + approximate_ratio_abs * Z_error) / (approximate_Z - Z_error)


def modulus_upper(value):
    """An exact rational |Re|+|Im| enclosure in the replays."""
    real, imaginary = expand(value).as_real_imag()
    return abs(real) + abs(imaginary)


def verify_pfaffian_differentiation():
    entries = symbols("a0:6")
    changes = symbols("h0:6")
    t = symbols("t", real=True)
    original, perturbation = zeros(4), zeros(4)
    cursor = 0
    for row in range(4):
        for column in range(row + 1, 4):
            original[row, column] = entries[cursor]
            original[column, row] = -entries[cursor]
            perturbation[row, column] = changes[cursor]
            perturbation[column, row] = -changes[cursor]
            cursor += 1
    polynomial = pfaffian(original + t * perturbation)
    target = ((entries[0] + t * changes[0]) * (entries[5] + t * changes[5])
              - (entries[1] + t * changes[1]) * (entries[4] + t * changes[4])
              + (entries[2] + t * changes[2]) * (entries[3] + t * changes[3]))
    assert expand(polynomial - target) == 0
    # Arbitrary complex skew forms: Pf(K)^2=det(K), including singular K.
    assert expand(pfaffian(original) ** 2 - original.det()) == 0
    assert expand(polynomial.diff(t).subs(t, 0) - target.diff(t).subs(t, 0)) == 0
    # The factor n in the Lipschitz theorem is sharp at n copies of J.
    for n in (1, 2, 6, 18):
        assert ((1 + t) ** n).diff(t).subs(t, 0) == n
        epsilon = Fraction(1, 1000)
        exact_difference = (1 + epsilon) ** n - 1
        assert exact_difference <= pfaffian_error(n, 1, epsilon)
        if n > 1:
            assert exact_difference > epsilon
    print("Skew-Pfaffian derivative: full 4-by-4 polynomial and sharp dimension factor n.")


def reduced_matrices():
    gamma = [kronecker_product(msigma(2), msigma(j)) for j in (1, 2, 3)]
    gamma.append(kronecker_product(msigma(1), eye(2)))
    charge = kronecker_product(eye(3), gamma[1] * gamma[3])
    axes = [eye(3)[:, j] for j in range(3)]
    adjoint = [Matrix.hstack(*(v.cross(w) for w in axes)) for v in axes]
    field = Matrix([
        [Rational(1, 10), 0, 0],
        [0, Rational(1, 9), 0],
        [0, 0, Rational(1, 8)],
        [Rational(1, 20), Rational(1, 30), 0],
    ])
    dirac = sum((
        field[mu, color] * kronecker_product(adjoint[color], gamma[mu])
        for mu in range(4) for color in range(3)
    ), zeros(12))
    assert dirac.conjugate().T == -dirac
    assert dirac.T * charge == charge * dirac
    assert sum(abs(v) for v in field) < Rational(1, 2)
    assert charge.conjugate().T * charge == eye(12)
    return dirac, charge, field


def bordered_from_columns(charge, source, site_columns, source_columns):
    n = charge.rows
    top = charge * (2 * eye(n) - 4 * site_columns)
    raw = Matrix.vstack(
        Matrix.hstack(top, 2 * charge * source_columns),
        Matrix.hstack(-2 * source * site_columns, source * source_columns),
    )
    # This restores the algebraic skew condition even for an inexact solve.
    return (raw - raw.T) / 2


def verify_actual_reduced_block():
    dirac, charge, field = reduced_matrices()
    lifted = 2 * eye(12) + dirac
    exact_inverse = lifted.inv()
    approximate_inverse = sum((
        (-dirac / 2) ** degree / 2 for degree in range(4)
    ), zeros(12))
    residual = eye(12) - lifted * approximate_inverse
    assert (residual - (-dirac / 2) ** 4).applyfunc(expand) == zeros(12)
    # ||d|| <= sum |A_mu^a| < 1/2, so both column residuals below have
    # operator norm <= (1/4)^4. M=1 is conservative: ||(2+d)^-1||<=1/2.
    eta = Fraction(1, 4 ** 4)
    exact_site = 2 * eye(12) - 4 * exact_inverse
    approximate_site = 2 * eye(12) - 4 * approximate_inverse
    reference_pf = pfaffian(2 * charge)
    exact_p = expand(pfaffian(charge * exact_site) / reference_pf)
    approximate_p = expand(pfaffian(charge * approximate_site) / reference_pf)
    gram = field.T * field
    fine_ratio = 4 * gram.det() / (
        4 * (4 + gram.trace()) ** 2 + 4 * gram.det()
    )
    assert expand(exact_p - fine_ratio) == 0
    assert exact_p > 0
    assert modulus_upper(approximate_p - exact_p) <= Rational(body_error(1, 1, eta))
    # Two actual fine Majorana sources, retaining original spin/color order.
    source = zeros(2, 12)
    source[0, 0] = 1
    source[1, 2] = 1
    exact_columns = exact_inverse * charge.inv() * source.T
    approximate_columns = approximate_inverse * charge.inv() * source.T
    exact_border = bordered_from_columns(charge, source, exact_inverse, exact_columns)
    approximate_border = bordered_from_columns(charge, source, approximate_inverse, approximate_columns)
    exact_numerator = pfaffian(exact_border) / reference_pf
    approximate_numerator = pfaffian(approximate_border) / reference_pf
    assert exact_numerator != 0
    assert modulus_upper(approximate_numerator - exact_numerator) <= Rational(source_error(1, 1, 1, 1, eta))
    wick = source * dirac.inv() * charge.inv() * source.T
    assert expand(exact_numerator - exact_p * pfaffian(wick)) == 0
    print("Actual 12-component SU(2) Schur block: full-column residual, body and bordered-source errors certified.")
    print("The bordered numerator agrees with ordinary Wick contraction wherever the physical Dirac inverse exists.")
    # At a twelve-dimensional physical kernel, all sources can be saturated.
    full_source = eye(12)
    zero_inverse = eye(12) / 2
    zero_border = bordered_from_columns(
        charge, full_source, zero_inverse, zero_inverse * charge.inv()
    )
    saturated = pfaffian(zero_border) / reference_pf
    assert pfaffian(zeros(12)) == 0
    assert saturated != 0
    assert saturated == Rational(-1, 64)
    print("At d=0: body Pfaffian is zero but the complete twelve-source bordered ratio before W(L) is -1/64.")


def verify_normalization_and_omitted_modes():
    bound = normalized_error(Fraction(1, 10), Fraction(1, 10000), 2, Fraction(1, 50000))
    assert bound == Fraction(11, 4995)
    try:
        normalized_error(Fraction(1, 10000), Fraction(1, 10000), 2, 0)
    except AssertionError:
        pass
    else:
        raise AssertionError("An uncertified denominator was accepted")
    # Exact positive finite control ensemble; not substituted for the Haar law.
    exact_weights = [Fraction(1, 1000000), Fraction(1, 1000000)]
    approximate_weights = [Fraction(1, 1000000), Fraction(2, 1000000)]
    exact_Z, approximate_Z = sum(exact_weights), sum(approximate_weights)
    exact_numerator, approximate_numerator = exact_weights[1], approximate_weights[1]
    numerator_error = abs(exact_numerator - approximate_numerator)
    z_error = abs(exact_Z - approximate_Z)
    ratio = approximate_numerator / approximate_Z
    actual_error = abs(exact_numerator / exact_Z - ratio)
    assert actual_error == Fraction(1, 6)
    assert actual_error <= normalized_error(approximate_Z, z_error, abs(ratio), numerator_error)
    assert actual_error > z_error
    # A projected column residual can vanish while the full residual is one.
    lifted = Matrix.diag(2, 5)
    source = Matrix([1, 1])
    columns = Matrix([Rational(1, 2), 0])
    full_residual = source - lifted * columns
    assert full_residual == Matrix([0, 1])
    assert full_residual[0] == 0 and full_residual.dot(full_residual) == 1
    for volume in (1, 3, 81):
        eta = Fraction(1, 120 * volume)
        assert eta <= Fraction(1, 12 * volume)
        assert body_error(volume, 1, eta) <= 36 * volume * eta
    print("Normalized a posteriori bound: 11/4995; nonpositive lower denominators rejected.")
    print("Negative controls: omitted residual modes and unnormalized coefficient reasoning both fail.")


if __name__ == "__main__":
    verify_pfaffian_differentiation()
    verify_actual_reduced_block()
    verify_normalization_and_omitted_modes()
    print("All quantum solver certificates passed with exact symbolic and rational arithmetic.")
