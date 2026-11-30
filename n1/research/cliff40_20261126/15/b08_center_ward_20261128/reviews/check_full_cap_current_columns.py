"""Exact checks for the triangular electric row, disjoint CAR and energy factors."""

from fractions import Fraction

import sympy as sp


def check_primitive(frame, tangent, scalar_tangent, row, derivative):
    """Compare coefficients of u and Du in the two differential operators."""
    inverse_frame = frame.inv()
    inverse_adjoint = inverse_frame.H
    frame_derivative = tangent + scalar_tangent * frame
    source = frame * row * frame.H
    source_derivative = (frame_derivative * row * frame.H
                         + frame * derivative * frame.H
                         + frame * row * frame_derivative.H)
    inverse_adjoint_derivative = -inverse_adjoint * frame_derivative.H * inverse_adjoint
    exact_value = inverse_frame * (source_derivative * inverse_adjoint
                                   + 2 * source * inverse_adjoint_derivative)
    gaussian_tangent = inverse_frame * tangent
    predicted = derivative + gaussian_tangent * row - row * gaussian_tangent.H
    assert (exact_value - predicted).applyfunc(sp.expand).is_zero_matrix
    assert 2 * inverse_frame * source * inverse_adjoint == 2 * row


lower = sp.Matrix([[0, 1], [0, 0]])
parity = sp.diag(1, -1)
eye = sp.eye(2)
c = [sp.kronecker_product(lower, eye), sp.kronecker_product(parity, lower)]
pair = c[0] * c[1]
frame = (sp.eye(4) + (1 + sp.I) * pair) * sp.diag(2, 3, 4, 6)
tangent = ((2 - sp.I) * pair * sp.diag(2, 3, 4, 6)
           + (sp.eye(4) + (1 + sp.I) * pair) * sp.diag(1, -2, 3, 1))
h = frame.inv() * tangent
for original in c:
    row = frame.inv() * original * frame
    derivative = row * h - h * row
    for scalar_tangent in (-7, 0, 11):
        check_primitive(frame, tangent, scalar_tangent, row, derivative)
        check_primitive(frame, tangent, scalar_tangent, row.H, derivative.H)

# Distinct supports include disjoint gauge matrices and odd canonical rows.
gauge_first = sp.Matrix([[1, sp.I], [2, 0]])
gauge_second = sp.Matrix([[0, 3], [-sp.I, 2]])
x = sp.kronecker_product(c[0], gauge_first, eye)
y = sp.kronecker_product(c[1].H, eye, gauge_second)
for phase in (1, -1, sp.I):
    total = x + phase * y
    assert (total.H * total + total * total.H
            == x.H * x + x * x.H + y.H * y + y * y.H)

# Test the normalized derivative formula on noncommuting transfer and generator.
square_root = sp.diag(1, 3, 5)
transfer = square_root**2
generator = sp.Matrix([[0, 2, -3], [-2, 0, 4], [3, -4, 0]])
relative = square_root.inv() * (generator * transfer - transfer * generator) * square_root.inv()
difference = square_root * generator * square_root.inv() - generator
for i in range(3):
    for j in range(3):
        assert difference[i, j] == -square_root[i, i] * relative[i, j] / (
            square_root[i, i] + square_root[j, j])

for eta in [Fraction(1, 10), Fraction(1, 2), Fraction(1), Fraction(2)]:
    delta = min(eta / 6, Fraction(1, 4))
    assert Fraction(3, 2) - (3 + eta) / 2 < 0
    assert 3 * (1 + delta) - (3 + eta) < 0

print("Twelve triangular differential identities, three disjoint CAR phases, "
      "all nine transfer derivative entries and four full-cap rates passed.")

# The inverse-transfer middle row for either coherent order, including the
# spatial gauge scalar differentiated on the appropriate side.
density = frame * frame.H
density_tangent = tangent * frame.H + frame * tangent.H
for original in c:
    for full_source, source_tangent in [
        (original * density, original * density_tangent),
        (density * original.H, density_tangent * original.H),
    ]:
        middle = density.inv() * full_source
        middle_tangent = density.inv() * (
            source_tangent - density_tangent * middle)
        for logarithmic_derivative in (-5, 0, 13):
            actual = density.inv() * (
                logarithmic_derivative * full_source + source_tangent)
            reconstructed = ((logarithmic_derivative * sp.eye(4)
                              + density.inv() * density_tangent)
                             * middle + middle_tangent)
            assert (actual - reconstructed).applyfunc(sp.expand).is_zero_matrix

print("Twelve inverse-transfer middle-row identities retain the spatial force "
      "and both Wilson coherent orders.")
