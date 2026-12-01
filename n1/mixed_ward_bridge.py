"""Exact algebraic checks for the mixed-Ward analytic bridge.

This checks finite algebraic fibers of the identities in mixed_ward_bridge.md,
not Craig's reconstruction, an infinite reciprocal-image sum, or a full lattice
cubic Ward equation. In particular, no numerical truncation is offered as a
proof of the analytic image estimates or of a continuum limit.

The gauge fiber is dense and noncommuting. Its analytic inverse-square-root
branch is built exactly with rational eigenvalues. The Majorana fiber retains
the contact term 1/2 and uses an exact algebraic square root. A separate
reciprocal-image fiber is evaluated directly at the complex null momentum
(t,0,0,i t), so no inverse of the zero-image Dirac matrix is used.

Run: python3 -I -B n1/mixed_ward_bridge.py
"""

from sympy import (
    I, Matrix, Rational, diag, eye, expand, kronecker_product,
    simplify, sqrt, symbols, zeros,
)
from sympy.physics.matrices import msigma


gamma = tuple(kronecker_product(msigma(2), msigma(j)) for j in (1, 2, 3)) + (
    kronecker_product(msigma(1), eye(2)),
)
charge = gamma[1] * gamma[3]


def slash(p):
    return sum((g * component for g, component in zip(gamma, p)), zeros(4))


def equal(left, right):
    assert left.shape == right.shape
    assert (left - right).applyfunc(simplify) == zeros(*left.shape)


def gauge_bridge():
    p = Matrix([1, 2, 2, 0])
    p2 = p.dot(p)
    maxwell = p2 * eye(4) - p * p.T
    reconstruction = Matrix([
        [2, 1, 0, 1], [0, 2, 1, 0], [1, 0, 2, 1], [0, 1, 0, 2],
    ])
    parameter = Rational(2)
    gauge_line = reconstruction.inv() * (I * p * parameter)
    scalar_inverse = parameter**2 + p2
    scalar_block = parameter / scalar_inverse
    inverse = (reconstruction.T * reconstruction + p2 * eye(4)).inv()
    original = inverse * reconstruction.T
    vector = (gauge_line * scalar_block - original * (I * p)) / p2
    repaired = original + vector * (-I * p).T
    other_inverse = (reconstruction * reconstruction.T + p2 * eye(4)).inv()
    equal(repaired * (I * p), gauge_line * scalar_block)
    equal(
        reconstruction * repaired,
        eye(4) - other_inverse * maxwell - p * p.T / scalar_inverse,
    )

    # A rational Householder matrix puts the gauge line on the first axis.
    direction = p / 3
    difference = eye(4)[:, 0] - direction
    orthogonal = eye(4) - 2 * difference * difference.T / difference.dot(difference)
    equal(orthogonal.T * orthogonal, eye(4))
    equal(orthogonal.T * maxwell * orthogonal, diag(0, 9, 9, 9))
    roots = (Rational(2), Rational(3), Rational(4))
    mixing = (Rational(1, 30), Rational(1, 40), Rational(1, 50))
    regular_basis = diag(2, *((root**2 - 1) / 9 for root in roots))
    root_basis = diag(1, *(1 / root for root in roots))
    for j, (root, off_diagonal) in enumerate(zip(roots, mixing), start=1):
        regular_basis[0, j] = regular_basis[j, 0] = off_diagonal
        root_basis[0, j] = -9 * off_diagonal / (root * (root + 1))
    regular = orthogonal * regular_basis * orthogonal.T
    root = orthogonal * root_basis * orthogonal.T
    assert regular * maxwell != maxwell * regular
    equal(root * root * (eye(4) + regular * maxwell), eye(4))

    covariance_regular = repaired * regular * repaired.T
    covariance = repaired * repaired.T / p2 + covariance_regular
    inverse_covariance = covariance.inv()
    opposite_gauge_line = -gauge_line.T
    gauge_denominator = (opposite_gauge_line * inverse_covariance * gauge_line)[0]
    hessian = (
        inverse_covariance
        - inverse_covariance * gauge_line * opposite_gauge_line * inverse_covariance
        / gauge_denominator
    )
    equal(
        repaired.T * hessian * repaired,
        (eye(4) + maxwell * regular).inv() * maxwell,
    )
    field_map = root * repaired.inv()
    equal(field_map.T * maxwell * field_map, hessian)
    equal(field_map * gauge_line, I * p / scalar_block)

    divided_root = root * root * (eye(4) + root).inv()
    equal(eye(4) - root, divided_root * regular * maxwell)
    equation_coefficient = (
        (-other_inverse + divided_root * regular)
        * (eye(4) + maxwell * regular) * repaired.T
    )
    gradient_coefficient = -p.T * repaired.inv() / scalar_inverse
    equal(
        reconstruction - field_map,
        equation_coefficient * hessian + p * gradient_coefficient,
    )
    assert (reconstruction - field_map - equation_coefficient * hessian) != zeros(4)

    # This is the finite matrix identity used to retain the original F variation.
    equal(
        field_map * original - eye(4),
        -divided_root * regular * maxwell + I * field_map * vector * p.T,
    )
    print("Dense gauge bridge: chain repair, both kinetic congruences, EOM/gradient factorization passed.")


def majorana_congruence():
    chirality = diag(1, 1, -1, -1)
    reality = (charge * chirality).inv()
    equal(reality * reality.conjugate(), -eye(4))
    equal(reality.T * charge * reality, charge.conjugate())
    for g in gamma:
        equal(reality.T * charge * g * reality, (charge * g).conjugate())
    p = Matrix([1, 0, 0, 0])
    kinetic = I * slash(p)
    image_vector = Matrix([0, 0, 0, I * sqrt(2929) / 50])
    regular = eye(4) / 2 + I * slash(image_vector)
    regular_opposite = eye(4) / 2 - I * slash(image_vector)
    product = regular * kinetic
    product_opposite = regular_opposite * (-kinetic)
    equal(product * product, Rational(576, 625) * eye(4))
    equal(product_opposite * product_opposite, Rational(576, 625) * eye(4))
    square_root = Rational(4, 5) * eye(4) + Rational(5, 8) * product
    square_root_opposite = Rational(4, 5) * eye(4) + Rational(5, 8) * product_opposite
    equal(square_root * square_root, eye(4) + product)
    equal(square_root_opposite * square_root_opposite, eye(4) + product_opposite)
    # The exact root eigenvalues are 7/5 and 1/5, both on the branch through +1.
    field_map = square_root.inv()
    field_map_opposite = square_root_opposite.inv()
    coarse = (kinetic.inv() + regular).inv()
    equal(field_map_opposite.T * charge * kinetic * field_map, charge * coarse)
    equal(regular_opposite.T * charge, charge * regular)
    divided_root = field_map * field_map * (eye(4) + field_map).inv()
    equal(
        field_map - eye(4),
        -divided_root * regular * (eye(4) + kinetic * regular) * coarse,
    )
    print("Majorana bridge: exact contact-one-half kinetic congruence and analytic EOM factor passed.")


def reciprocal_image_and_gradient():
    t = symbols("t")
    null_momentum = Matrix([t, 0, 0, I * t])
    shifted = null_momentum + Matrix([2, 0, 0, 0])
    zero_kinetic = I * slash(null_momentum)
    image_kinetic = I * slash(shifted)
    image_average = Rational(1, 3)
    regular = eye(4) / 2 + image_average**2 * image_kinetic.inv()
    coarse = (eye(4) + zero_kinetic * regular).inv() * zero_kinetic
    zero_lift = eye(4) - regular * coarse
    image_lift = image_kinetic.inv() * image_average * coarse
    equal(zero_kinetic * zero_lift, coarse)
    equal(image_kinetic * image_lift, image_average * coarse)
    equal(zero_lift + image_average * image_lift, eye(4) - coarse / 2)
    equal(null_momentum.T * null_momentum, zeros(1))
    assert image_kinetic.det().subs(t, 0) != 0

    r = Matrix(symbols("r1:5"))
    s = Matrix(symbols("s1:5"))
    p = -r - s
    equal(charge * slash(p), slash(r).T * charge - charge * slash(s))
    # A current's divergence is explicitly a fermion equation, not merely zero
    # when evaluated on a selected spinor.
    equal(charge * slash(p), -slash(p).T * charge)
    equal((I * slash(p)) * (I * slash(p)), -p.dot(p) * eye(4))
    print("Alias bridge: null zero image retained; nonzero image and longitudinal insertion factor through equations.")


if __name__ == "__main__":
    gauge_bridge()
    majorana_congruence()
    reciprocal_image_and_gradient()
