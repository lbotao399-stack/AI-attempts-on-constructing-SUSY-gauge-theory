"""Exact checks of the fixed-clock Ward mass formulas; no lattice root sampling."""

from fractions import Fraction as Q
from math import factorial

from sympy import Rational, diff, expand, integrate, simplify, symbols


def check_finite_time_images():
    # lambda=exp(-E); rational choices exercise the P/AP image formulas
    # independently of a dispersion relation, with all central stencils interior.
    N, t = 24, 5
    g, f, u, magnetic = Q(2, 3), Q(3, 5), Q(5, 4), Q(7, 9)
    sinh_g, sinh_f = (1/g - g)/2, (1/f - f)/2

    def gauge(s):
        return magnetic*(g**s + g**(N-s))/(2*sinh_g*(1 - g**N))

    def fermion(s):
        return (f**s - f**(N-s))/(2*u*sinh_f*(1 + f**N))

    def delta(function, s):
        return (function(s + 1) - function(s - 1))/2

    def delta2(function, s):
        return (function(s + 2) - 2*function(s) + function(s - 2))/4

    da = -magnetic*(g**t - g**(N-t))/(2*(1 - g**N))
    df = -(f**t + f**(N-t))/(2*u*(1 + f**N))
    assert gauge(N-t) == gauge(t) and fermion(N-t) == -fermion(t)
    assert delta(gauge, t) == da and delta(fermion, t) == df
    assert delta2(gauge, t) == sinh_g**2 * gauge(t)
    assert delta2(fermion, t) == sinh_f**2 * fermion(t)
    H = -gauge(t)*df - da*fermion(t)
    J = -delta2(gauge, t)*fermion(t) - da*df
    assert H > 0 and J < 0
    print("P/AP images, both centered differences, H > 0 and J < 0: exact")


def check_dispersion():
    m, w, squares = symbols("m w squares")
    u = 1 + m + w
    # sum(sin(q_j)^2) = 2*w - sum((1-cos(q_j))^2).
    cosh_f = (u**2 + 1 + 2*w - squares)/(2*u)
    d = m + (w**2 + squares - m**2)/(2*u)
    assert simplify(u - cosh_f - d) == 0
    expected = 1 - m/u - (w**2 + squares - m**2)/(2*u**2)
    assert simplify(diff(d, m) - expected) == 0
    xi = symbols("xi1:4")
    r2 = sum(v*v for v in xi)
    angular_jet = (r2**2 + sum(v**4 for v in xi))/8
    leading_w = r2/2
    leading_squares = sum((v*v/2)**2 for v in xi)
    assert expand((leading_w**2 + leading_squares)/2 - angular_jet) == 0
    print("Wilson dispersion, exact mass derivative and fourth-order jet: symbolic")


def check_projection_and_mass():
    s, e = symbols("s e", nonzero=True)  # e is the limiting exp(-s).
    A, dA, d2A = s*e, -s**2*e, s**3*e
    F, dF = e/(2*s), -e/2
    assert simplify(-A*dF - dA*F - s*e**2) == 0
    assert simplify(-d2A*F - dA*dF + s**2*e**2) == 0
    mu = symbols("mu")
    # Direct angular integral on S^2: average of one coordinate's fourth power.
    x = symbols("x")
    fourth = integrate(x**4, (x, -1, 1))/2
    assert fourth == Rational(1, 5)

    def moment(k):
        return Rational(factorial(k), 2**(k + 1))

    h_times_pi2 = moment(3)/2
    t_times_pi2 = -moment(4)/2
    b = mu + (1 + 3*fourth)*moment(7)/(8*moment(3))
    assert h_times_pi2 == Rational(3, 16) and t_times_pi2 == -Rational(3, 8)
    assert h_times_pi2*t_times_pi2 == -Rational(9, 128)
    assert simplify(b - mu) == Rational(21, 2) and diff(b, mu) == 1
    assert b.subs(mu, -11) < 0 < b.subs(mu, -10)
    s_times_pi2 = -(1 + 3*fourth)*moment(6)/16
    z_unit = -s_times_pi2/t_times_pi2
    T = symbols("T", positive=True)
    b_unit_root = -Rational(21, 2)
    scalar = s_times_pi2/T**7 + z_unit*t_times_pi2/T**5
    temporal = h_times_pi2*(T**4*b_unit_root + Rational(21, 2))/T**8
    assert s_times_pi2 == -Rational(9, 16) and z_unit == -Rational(3, 2)
    assert simplify(scalar - Rational(9, 16)*(T**-5 - T**-7)) == 0
    assert simplify(temporal - Rational(63, 32)*(T**-8 - T**-4)) == 0
    print("n^4*h_gamma*pi^2 -> 3/16, n^5*T1*pi^2 -> -3/8, n^9*det*pi^4 -> -9/128")
    print("scaled fitted mass -> mu+21/2, slope 1, signs at -11 and -10: exact")
    print("unit-clock n^2*z -> -3/2; both fixed-mixing clock residuals: symbolic")


if __name__ == "__main__":
    check_finite_time_images()
    check_dispersion()
    check_projection_and_mass()
