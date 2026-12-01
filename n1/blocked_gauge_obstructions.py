"""Exact diagnostics for three invalid shortcuts in blocked gauge theory.

These calculations do not evaluate Craig's reconstruction. The first uses the
specified tensor-product hat/Whitney interpolant as a counterexample to a
generic claim about gauge-compatible reconstruction. The second retains the
fine gauge directions of the ungauge-fixed Maxwell operator. The third uses
only the reciprocal-mode values forced on the proposed linear scalar block;
it rules out treating that block itself as a non-Abelian Lie homomorphism.

No floating-point evaluation or reciprocal-image truncation is used.
"""

from sympy import (
    I, Matrix, Rational, cos, cosh, diff, exp, integrate, oo, pi, simplify,
    sin, solve, summation, symbols, trigsimp, zeros,
)


def hat_maxwell_null_shell():
    """Compute the complete image sum for one transverse null polarization.

    Let beta(k)=prod_nu sinc(k_nu/2)^2 and
    I_mu,mu(k)=i*k_mu*beta(k)/(exp(i*k_mu)-1), with removable values filled in.
    Thus I(k)q(k)=i*k*beta(k). At p=(t,0,0,i*t), A=e_2, only reciprocal
    images on the 1--4 plane survive. The squared interpolation factors have
    the exact one-dimensional sums calculated below.

    The partial-fraction identity sum_n (x+2*pi*n)^(-2)=1/(4*sin(x/2)^2)
    and two derivatives give the fourth-power denominator sum. This sums
    every reciprocal image before taking the fourth derivative at t=0.
    """
    x, t = symbols("x t", real=True)
    denominator_sum_2 = 1 / (4 * sin(x / 2) ** 2)
    denominator_sum_4 = diff(denominator_sum_2, x, 2) / 6

    image_sum_0 = trigsimp(16 * sin(x / 2) ** 4 * denominator_sum_4)
    image_sum_2 = trigsimp(16 * sin(x / 2) ** 4 * denominator_sum_2)
    assert trigsimp(image_sum_0 - (2 + cos(x)) / 3) == 0
    assert trigsimp(image_sum_2 - 2 * (1 - cos(x))) == 0

    momentum = Matrix([t, 0, 0, I * t])
    polarization = Matrix([0, 1, 0, 0])
    assert (momentum.T * momentum)[0] == 0
    assert (momentum.T * polarization)[0] == 0
    assert polarization != zeros(4, 1)

    # The zero-image transverse Maxwell coefficient is exactly p^2=0.
    # The full pullback retains the other continuum reciprocal images.
    h22 = (
        2 * (1 - cos(t)) * (2 + cosh(t))
        + 2 * (1 - cosh(t)) * (2 + cos(t))
    ) / 3
    assert all(diff(h22, t, order).subs(t, 0) == 0 for order in range(4))
    assert diff(h22, t, 4).subs(t, 0) == 4

    # Independent attribution of this nonzero derivative to the axis images.
    # The nonzero images on either axis each contribute 1/(2*pi*n)^2 to
    # the coefficient of t^4; images on both axes first contribute at t^8.
    n = symbols("n", integer=True, positive=True)
    axis_image_sum = 2 * summation(1 / (2 * pi * n) ** 2, (n, 1, oo))
    assert axis_image_sum == Rational(1, 12)
    assert 24 * (axis_image_sum + axis_image_sum) == 4
    print("Hat-interpolant Maxwell diagnostic: p^2=0, but d^4 H_22/dt^4 at 0 = 4.")


def invisible_fine_gauge_mode():
    """Exhibit a genuine nonzero kernel of the ungauge-fixed Schur operator.

    For componentwise unit-cell averaging Pi, P=Pi^dagger Pi. The gradient
    below has Pi*a=0 and Maxwell Hessian*a=0, hence (H_Maxwell+2P)*a=0.
    More generally the same conclusion follows for a compatible gauge block
    Pi_g*d=q*Pi_0 whenever Pi_0 kills this scalar mode.
    """
    coordinates = symbols("x1 x2 x3 x4", real=True)
    scalar = cos(2 * pi * coordinates[0])
    potential = Matrix([diff(scalar, coordinate) for coordinate in coordinates])
    half = Rational(1, 2)
    scalar_average = integrate(scalar, (coordinates[0], -half, half))
    potential_average = potential.applyfunc(
        lambda value: integrate(value, (coordinates[0], -half, half))
    )
    assert scalar_average == 0
    assert potential_average == zeros(4, 1)
    assert potential.subs(coordinates[0], Rational(1, 4)) == Matrix([-2 * pi, 0, 0, 0])

    divergence = sum(diff(potential[mu], coordinates[mu]) for mu in range(4))
    maxwell_image = Matrix([
        -sum(diff(potential[mu], coordinate, 2) for coordinate in coordinates)
        + diff(divergence, coordinates[mu])
        for mu in range(4)
    ])
    curvature = Matrix(4, 4, lambda mu, nu:
        diff(potential[nu], coordinates[mu]) - diff(potential[mu], coordinates[nu])
    )
    assert curvature == zeros(4)
    assert maxwell_image == zeros(4, 1)
    # Pi*a=0 makes its adjoint extension zero, including on every unit cell.
    assert maxwell_image + 2 * potential_average == zeros(4, 1)
    print("Fine-gauge diagnostic: a nonzero periodic pure gauge lies in ker(H_Maxwell + 2P).")


def reciprocal_modes_are_not_a_gauge_ideal():
    """The linear scalar block's kernel is not an SU(2) Lie ideal.

    From J(k)q(k)=i*k*t(k), one has t(2*pi*l)=0 for l!=0.
    The proposed b0=t(-k)/(t(-k)t(k)+k^2) therefore has values
    b0(2*pi*l)=0 and b0(0)=1. Opposite reciprocal modes in two
    noncommuting color directions have a constant nonzero commutator.

    The explicit real antisymmetric matrices merely witness the adjoint
    su(2) bracket; they do not change any normalization of the action.
    """
    x = symbols("x", real=True)
    generator_1 = Matrix([[0, 0, 0], [0, 0, -1], [0, 1, 0]])
    generator_2 = Matrix([[0, 0, 1], [0, 0, 0], [-1, 0, 0]])
    generator_3 = Matrix([[0, -1, 0], [1, 0, 0], [0, 0, 0]])
    assert generator_1.T == -generator_1
    assert generator_2.T == -generator_2
    assert generator_1 * generator_2 - generator_2 * generator_1 == generator_3
    assert generator_3 != zeros(3)

    reciprocal_momentum = Matrix([2 * pi, 0, 0, 0])
    link_gradient = reciprocal_momentum.applyfunc(lambda value: exp(I * value) - 1)
    assert link_gradient == zeros(4, 1)
    assert reciprocal_momentum != zeros(4, 1)
    # The first component of i*k*t=0 forces t=0 at both reciprocal momenta.
    t_plus, t_minus = symbols("t_plus t_minus")
    assert solve(I * reciprocal_momentum[0] * t_plus, t_plus) == [0]
    assert solve(-I * reciprocal_momentum[0] * t_minus, t_minus) == [0]
    b0_reciprocal = (t_minus / (t_minus * t_plus + 4 * pi ** 2)).subs(
        {t_plus: 0, t_minus: 0}
    )
    assert b0_reciprocal == 0
    b0_zero = Rational(1, 1)

    mode_1 = exp(2 * pi * I * x) * generator_1
    mode_2 = exp(-2 * pi * I * x) * generator_2
    commutator = (mode_1 * mode_2 - mode_2 * mode_1).applyfunc(simplify)
    assert commutator == generator_3
    blocked_1 = b0_reciprocal * generator_1
    blocked_2 = b0_reciprocal * generator_2
    blocked_commutator = b0_zero * commutator
    assert blocked_1 == blocked_2 == zeros(3)
    assert blocked_1 * blocked_2 - blocked_2 * blocked_1 == zeros(3)
    assert blocked_commutator == generator_3
    assert blocked_commutator != blocked_1 * blocked_2 - blocked_2 * blocked_1
    print("Gauge-algebra diagnostic: two killed reciprocal modes have a surviving nonzero su(2) commutator.")


if __name__ == "__main__":
    hat_maxwell_null_shell()
    invisible_fine_gauge_mode()
    reciprocal_modes_are_not_a_gauge_ideal()
    print("Three obstruction diagnostics passed; no claim about Craig's actual reconstruction was tested.")
