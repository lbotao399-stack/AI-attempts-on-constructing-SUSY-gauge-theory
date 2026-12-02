"""Rational checks for the two clover probes and the centered time estimate."""

from fractions import Fraction as F
from math import factorial, prod

import sympy as sp


def radial(power):
    """Moment of y**power for normalized y**3 exp(-2y) dy."""
    return sp.Rational(factorial(3 + power), 2**(4 + power)) / sp.Rational(3, 8)


def check_probes():
    mass = sp.Symbol("mu", real=True)
    s4, s6 = sp.Rational(3, 5), sp.Rational(3, 7)
    s4_squared = sp.Rational(3, 9) + sp.Rational(6, 105)
    alpha, alpha_squared = (1 + s4)/4, (1 + 2*s4 + s4_squared)/16
    transverse = (s6 - s4_squared)/2
    uz = alpha/4
    zz = alpha_squared/16 + transverse/64
    assert uz*radial(2) == sp.Rational(1, 2)
    assert zz*radial(4) == sp.Rational(35, 64)
    assert -2*uz*radial(3) == -3 and -2*zz*radial(5) == -sp.Rational(35, 8)

    def scalar_uz(extra):
        return -(mass*radial(extra-1) + alpha/2*radial(extra+3))/2

    def scalar_zz(extra):
        return -mass*alpha/4*radial(extra+1) - alpha_squared/8*radial(extra+5)

    assert scalar_uz(0) == -mass/3 - sp.Rational(3, 2)
    assert scalar_zz(0) == -mass/5 - sp.Rational(17, 4)
    duz, dzz = -2*scalar_uz(1), -2*scalar_zz(1)
    assert duz == mass + sp.Rational(21, 2)
    assert dzz == mass + sp.Rational(153, 4)

    mixing, fitted = sp.symbols("mixing fitted")
    eq_full = (3-2*mixing, -duz+fitted)
    eq_contrast = (sp.Rational(35, 8)-sp.Rational(3, 2)*mixing,
                   -dzz+mixing*duz/2+fitted/2)
    u = sp.solve(eq_full, (mixing, fitted))
    z = sp.solve(eq_contrast, (mixing, fitted))
    assert u[mixing] == sp.Rational(3, 2) and u[fitted] == duz
    assert z[mixing] == sp.Rational(35, 12)
    assert z[fitted] == sp.Rational(367, 8)-11*mass/12
    assert abs(sp.Matrix(eq_full).jacobian((mixing, fitted)).det()) == 2
    assert abs(sp.Matrix(eq_contrast).jacobian((mixing, fitted)).det()) == sp.Rational(3, 4)
    root, = sp.solve(z[fitted], mass)
    assert root == sp.Rational(1101, 22)
    assert u[fitted].subs(mass, root) == sp.Rational(666, 11)
    assert eq_contrast[0].subs(u) == sp.Rational(17, 8)
    assert sp.expand(eq_contrast[1].subs(u)) == mass/4-sp.Rational(201, 8)

    direction = sp.Symbol("l", real=True)
    c2 = 1 + direction/2
    tau1 = -2 - 3*direction/2
    tau2 = direction*duz/2
    s1 = 3 + 35*direction/8
    s2 = -duz - direction*dzz
    determinant = -c2*tau1
    numerator = sp.expand(s2*tau1-s1*tau2)
    assert determinant.subs(direction, -1) == sp.Rational(1, 4)
    assert 4*numerator.subs(direction, -1) == -sp.Rational(675, 8)-11*mass/4
    assert determinant.subs(direction, -2) == 0
    assert sp.diff(determinant, direction).subs(direction, -2) == -sp.Rational(1, 2)
    assert sp.solve(numerator.subs(direction, -2), mass) == [sp.Rational(45, 38)]
    assert tau1.subs(direction, -2) == 1
    assert sp.diff(numerator, direction).subs(direction, -1) == sp.Rational(123, 16)+27*mass/8
    assert numerator.subs(direction, -sp.Rational(4, 3)) == -sp.Rational(119, 6)-17*mass/9


def check_interpolation():
    for degree in range(1, 9):
        for step in (2, 3, 7):
            nodes = [j*step for j in range(-degree, degree+1)]
            weights = []
            for node in nodes:
                def weight(offset):
                    return prod(F(offset - other, node - other)
                                for other in nodes if other != node)
                diff = (weight(1) - weight(-1))/2
                assert abs(diff) <= (F(2, abs(node)) if node else 0)
                weights.append(diff)
            for power in range(2*degree+1):
                result = sum(w * node**power for w, node in zip(weights, nodes))
                assert result == F(1-(-1)**power, 2)
            radius = 2*degree*step
            ratio = prod(F((j*step)**2, radius**2-(j*step)**2)
                         for j in range(1, degree+1))
            assert ratio <= F(1, 3**degree)


if __name__ == "__main__":
    check_probes()
    check_interpolation()
    print("PASS: transverse and radial moments, two fitted current/mass systems, "
          "both residuals, signed-probe zero and 24 exact interpolation stencils")
