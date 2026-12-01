"""Exact algebra checks for the connection-dependent nonlinear gauge block.

The continuum kernels Q, b0 and T and the radial-curvature construction are
defined in nonlinear_gauge_block.md. This script verifies their required
homogeneous gauge-algebra identities, with two genuine exterior generators.
It does not replace the infinite-kernel locality proof with a finite example.

Conventions: sa=dc+[a,c], sc=-c*c, sU=U*c_y-c_x*U. In particular, s is odd:
at a=0, s[a,c]=(dc)c+c(dc), not their ordinary commutator.
"""

from sympy import I, Matrix, Rational, diff, exp, eye, pi, simplify, symbols, zeros


GENERATORS = (
    Matrix([[0, 0, 0], [0, 0, -1], [0, 1, 0]]),
    Matrix([[0, 0, 1], [0, 0, 0], [-1, 0, 0]]),
    Matrix([[0, -1, 0], [1, 0, 0], [0, 0, 0]]),
)


def normalized(expression):
    """Sparse matrices with coefficients in Lambda(zeta_1,zeta_2)."""
    result = {}
    for mask, matrix in expression.items():
        matrix = matrix.applyfunc(lambda value: simplify(value.expand()))
        if matrix != zeros(3):
            result[mask] = matrix
    return result


def add(*expressions):
    result = {}
    for expression in expressions:
        for mask, matrix in expression.items():
            result[mask] = result.get(mask, zeros(3)) + matrix
    return normalized(result)


def scale(coefficient, expression):
    return normalized({mask: coefficient * matrix for mask, matrix in expression.items()})


def multiply(left, right):
    result = {}
    for left_mask, left_matrix in left.items():
        for right_mask, right_matrix in right.items():
            if left_mask & right_mask:
                continue
            inversions = sum(
                bool(left_mask & (1 << i)) and bool(right_mask & (1 << j))
                for i in range(2) for j in range(i)
            )
            sign = -1 if inversions % 2 else 1
            mask = left_mask | right_mask
            result[mask] = result.get(mask, zeros(3)) + sign * left_matrix * right_matrix
    return normalized(result)


def commutator(left, right):
    """Ordinary matrix commutator, with exterior signs inside the products."""
    return add(multiply(left, right), scale(-1, multiply(right, left)))


def anticommutator(left, right):
    return add(multiply(left, right), multiply(right, left))


def assert_equal(left, right):
    assert add(left, scale(-1, right)) == {}


def check_exterior_signs():
    zeta_1, zeta_2 = {1: eye(3)}, {2: eye(3)}
    assert multiply(zeta_1, zeta_1) == {}
    assert multiply(zeta_2, zeta_2) == {}
    assert_equal(multiply(zeta_1, zeta_2), scale(-1, multiply(zeta_2, zeta_1)))
    assert GENERATORS[0] * GENERATORS[1] - GENERATORS[1] * GENERATORS[0] == GENERATORS[2]
    assert GENERATORS[2] != zeros(3)


def check_dressed_ghost_coefficient():
    """Extract the field-linear coefficient directly from the exponential.

    X=Ta is even. At zero field, sX=b-c_x; its field-linear part is T[a,c].
    The derivative of X^2/2 is ((sX)X+X(sX))/2. Multiplication by h^{-1}
    then produces the minus sign in h^{-1}sh=sX-[X,sX]/2 at this degree.
    """
    b1, b2, x1, x2, x3, z1, z2 = symbols("b1 b2 x1 x2 x3 z1 z2")
    c_site = {1: GENERATORS[0], 2: GENERATORS[1]}
    blocked = {1: b1 * GENERATORS[0], 2: b2 * GENERATORS[1]}
    field = {0: x1 * GENERATORS[0] + x2 * GENERATORS[1] + x3 * GENERATORS[2]}
    variation_0 = add(blocked, scale(-1, c_site))
    variation_1 = {1: z1 * GENERATORS[1], 2: z2 * GENERATORS[2]}

    # Direct homogeneous coefficients from h=1+X+X^2/2 and h^{-1}=1-X+X^2/2.
    dressed_c_1 = commutator(c_site, field)
    derivative_exponential_1 = add(
        variation_1,
        scale(Rational(1, 2), anticommutator(variation_0, field)),
    )
    dressed_derivative_1 = add(
        derivative_exponential_1,
        scale(-1, multiply(field, variation_0)),
    )
    actual_1 = add(dressed_c_1, dressed_derivative_1)
    expected_1 = add(
        variation_1,
        scale(Rational(1, 2), commutator(add(c_site, blocked), field)),
    )
    assert_equal(actual_1, expected_1)
    assert_equal(add(c_site, variation_0), blocked)
    assert expected_1 != {}

    # A changed Maurer--Cartan sign is detected, not silently tolerated.
    wrong_1 = add(
        dressed_c_1, variation_1,
        scale(Rational(1, 2), commutator(field, variation_0)),
    )
    assert add(wrong_1, scale(-1, expected_1)) != {}
    print("Ghost coefficient: c'^(1)=T[a,c]+[c_x+b0*c,Ta]/2, with the exponential sign verified.")


def check_general_quadratic_brst_repair():
    """Check the odd differential identity for arbitrary block multipliers.

    b1 and b2 stand for b0 at two external momenta, and b12 for b0 at their
    sum. No multiplicativity relation is imposed on these three numbers.
    T d(c^2)=b0(c^2)-c_x^2 is the exact radial integration identity.
    """
    b1, b2, b12 = symbols("b1 b2 b12")
    c_site = {1: GENERATORS[0], 2: GENERATORS[1]}
    blocked = {1: b1 * GENERATORS[0], 2: b2 * GENERATORS[1]}
    c_square = multiply(c_site, c_site)
    blocked_square = multiply(blocked, blocked)
    block_of_square = {3: b12 * GENERATORS[2]}
    assert c_square == {3: GENERATORS[2]}
    assert blocked_square == {3: b1 * b2 * GENERATORS[2]}

    s_leading_ghost = scale(-1, block_of_square)
    s_connection_commutator = add(block_of_square, scale(-1, c_square))
    s_frame_commutator = scale(
        Rational(-1, 2),
        anticommutator(add(c_site, blocked), add(blocked, scale(-1, c_site))),
    )
    assert_equal(s_frame_commutator, add(c_square, scale(-1, blocked_square)))
    residual = add(
        s_leading_ghost, s_connection_commutator,
        s_frame_commutator, blocked_square,
    )
    assert residual == {}

    # Omitting either genuinely needed field-dependent piece fails generically.
    assert add(s_leading_ghost, s_connection_commutator, blocked_square) != {}
    assert add(s_leading_ghost, s_frame_commutator, blocked_square) != {}
    assert add(s_leading_ghost, blocked_square) != {}
    print("Quadratic BRST certificate: sc'+(c')^2=0 without assuming b0 preserves products or brackets.")


def check_opposite_reciprocal_modes():
    """Repair the exact counterexample furnished by the actual gauge chain."""
    x = symbols("x", real=True)
    fine_ghost = {
        1: exp(2 * pi * I * x) * GENERATORS[0],
        2: exp(-2 * pi * I * x) * GENERATORS[1],
    }
    fine_square = multiply(fine_ghost, fine_ghost)
    assert fine_square == {3: GENERATORS[2]}
    assert all(matrix.applyfunc(lambda value: diff(value, x)) == zeros(3)
               for matrix in fine_square.values())
    assert exp(2 * pi * I) - 1 == 0
    assert 2 * pi != 0

    # J q=i p t forces t=0 at nonzero reciprocal momenta; b0 is then zero.
    t_plus, t_minus = symbols("t_plus t_minus")
    reciprocal_block = (t_minus / (t_minus * t_plus + 4 * pi ** 2)).subs(
        {t_plus: 0, t_minus: 0}
    )
    assert reciprocal_block == 0
    blocked = {}
    c_site = {1: GENERATORS[0], 2: GENERATORS[1]}
    block_of_square = fine_square  # b0(0)=1.
    s_leading_ghost = scale(-1, block_of_square)
    s_connection_commutator = {}  # T d(c^2)=0 for this constant product.
    s_frame_commutator = scale(
        Rational(-1, 2),
        anticommutator(c_site, scale(-1, c_site)),
    )
    assert s_leading_ghost == {3: -GENERATORS[2]}
    assert s_frame_commutator == {3: GENERATORS[2]}
    assert s_leading_ghost != {}
    assert s_frame_commutator != {}
    assert add(
        s_leading_ghost, s_connection_commutator,
        s_frame_commutator, multiply(blocked, blocked),
    ) == {}
    print("Reciprocal modes: the missing -zeta1*zeta2*[T1,T2] is canceled by +zeta1*zeta2*[T1,T2].")


def check_log_link_brst_sign():
    """Derive the base-link sign from s(exp A)=exp(A)c_y-c_x exp(A).

    The field-linear derivative of exp(A) contains
    (A*sA^(0)+sA^(0)*A)/2 in addition to sA^(1).
    """
    a1, a2, a3 = symbols("a1 a2 a3")
    field = {0: a1 * GENERATORS[0] + a2 * GENERATORS[1] + a3 * GENERATORS[2]}
    ghost_x = {1: GENERATORS[0], 2: 2 * GENERATORS[1]}
    ghost_y = {1: 3 * GENERATORS[1], 2: GENERATORS[2]}
    correction_x = {1: a1 * GENERATORS[2], 2: a3 * GENERATORS[0]}
    correction_y = {1: a2 * GENERATORS[0], 2: a1 * GENERATORS[2]}
    variation_0 = add(ghost_y, scale(-1, ghost_x))
    variation_1 = add(
        correction_y, scale(-1, correction_x),
        scale(Rational(1, 2), commutator(field, add(ghost_x, ghost_y))),
    )
    derivative_exponential_1 = add(
        variation_1,
        scale(Rational(1, 2), anticommutator(field, variation_0)),
    )
    endpoint_law_1 = add(
        correction_y, scale(-1, correction_x),
        multiply(field, ghost_y), scale(-1, multiply(ghost_x, field)),
    )
    assert_equal(derivative_exponential_1, endpoint_law_1)
    wrong_variation_1 = add(
        correction_y, scale(-1, correction_x),
        scale(Rational(-1, 2), commutator(field, add(ghost_x, ghost_y))),
    )
    assert add(wrong_variation_1, scale(-1, variation_1)) != {}
    print("Log-link coefficient: sA=c_y-c_x+[A,c_x+c_y]/2 at the displayed degrees; the sign is positive.")


if __name__ == "__main__":
    check_exterior_signs()
    check_dressed_ghost_coefficient()
    check_general_quadratic_brst_repair()
    check_opposite_reciprocal_modes()
    check_log_link_brst_sign()
    print("Nonlinear gauge-block algebra certificates passed; no mixed SUSY or Schur-inverse claim is made.")
