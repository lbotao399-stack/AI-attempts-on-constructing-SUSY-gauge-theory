"""Exact finite checks for the soft mass that represents the terminal source."""

from sympy import Matrix, Rational, diag, eye, kronecker_product, zeros


def model(singular):
    spin = eye(4)
    spin_swap = zeros(2).row_join(eye(2)).col_join(eye(2).row_join(zeros(2)))
    site_rotation = Matrix([[0, 1, 0], [-1, 0, 0], [0, 0, 0]])
    kinetic = kronecker_product(spin_swap, site_rotation)
    active = diag(1, 1, 0 if singular else 1)
    operator = (eye(12) + kinetic).inv() * kronecker_product(spin, active)
    pin = Matrix([1, 0, 1])
    curvature = kronecker_product(spin, pin * pin.T / 3)
    charge_pair = Matrix([[0, 1], [-1, 0]])
    charge = kronecker_product(diag(-charge_pair, charge_pair), eye(3))
    return operator, curvature, charge


def verify(singular, row):
    operator, curvature, charge = model(singular)
    unit = eye(operator.rows)
    projection_row = kronecker_product(eye(4), Matrix([row]))
    assert projection_row * projection_row.T == eye(4)
    lifted = operator + curvature**2
    inverse = lifted.inv()
    averaged = (inverse + inverse.T) / 2
    filtered = projection_row * averaged * curvature**2
    kernel = operator.nullspace()
    for vector in kernel:
        assert filtered * vector == projection_row * vector

    for width in [9, 81, 729]:
        contact = Rational(width + 1, 2 * width)
        bare_contact = Rational(width - 1, 2 * width)
        mass = filtered.T * filtered / (width * contact)
        assert mass.rank() <= projection_row.rows
        assert mass.T * charge == charge * mass
        # Determinants of the undivided top and of the positive mass comparison.
        actual = bare_contact**4 * (
            operator + projection_row.T * projection_row / (width * bare_contact)
        ).det()
        comparison = contact**4 * (operator + (unit - operator) * mass).det()
        detected = all((projection_row * v).norm() > 0 for v in kernel)
        # In these fixtures the kernel basis has four disjoint spin supports.
        assert (actual > 0) == detected and (comparison > 0) == detected
        if not singular:
            centered = operator.inv() - unit
            first = projection_row * centered * projection_row.T
            second = filtered * centered * filtered.T
            assert first.T == -first and second.T == -second
            assert actual == operator.det() * (contact * eye(4) + first / width).det()
            assert comparison == operator.det() * (contact * eye(4) + second / width).det()
            # The skew error is normal, so its spectral radius is bounded by a row sum.
            error = max(sum(abs(x) for x in (first-second).row(i)) for i in range(4))
            factor = (1 + error / (width * contact))**4
            assert comparison / factor <= actual <= comparison * factor
        elif detected:
            # A rank-four source saturates exactly this four-dimensional kernel.
            assert actual == comparison


def verify_equation_of_motion(singular):
    operator, _, _ = model(singular)
    unit = eye(operator.rows)
    direction = Matrix([Rational(3, 5), 0, Rational(4, 5)])
    projector = kronecker_product(eye(4), direction * direction.T)
    curvature = Rational(3, 4) * projector
    metric = unit + projector / 4
    half = Rational(3, 5) * projector
    inverse = (operator + curvature**2).inv()
    residual = metric * (unit - curvature * inverse * curvature) * metric
    even = (inverse + inverse.T) * curvature * metric / 2
    right = metric * curvature * inverse
    assert residual * half == right * operator
    for strength in (Rational(1, 5), Rational(1, 3)):
        shifted = strength * unit + (1-strength) * residual
        square_inverse = shifted.inv() * shifted.inv().T
        soft = strength**2 * square_inverse
        coefficient = (inverse + inverse.T * (2*operator-unit).T) / 2
        coefficient += (1-strength**2) * even * square_inverse * residual.T * right
        assert unit - even * soft * half == coefficient * operator
        for vector in operator.nullspace():
            assert even * soft * half * vector == vector


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    for singular in [False, True]:
        for row in [[Rational(3, 5), 0, Rational(4, 5)], [1, 0, 0]]:
            verify(singular, row)
    print("12 exact top/mass comparisons on invertible, detected and undetected fixtures passed.")
    for singular in [False, True]:
        verify_equation_of_motion(singular)
    print("Four exact soft-row equations of motion passed, including the kernel pairing.")
