"""Exact checks for the relative Taylor projection, counterterms, and shell rates."""

from fractions import Fraction
from itertools import product
from math import factorial, prod

import sympy as sp


def taylor(polynomial, variables, degree):
    return sum(c * prod(v**n for v, n in zip(variables, exponents))
               for exponents, c in sp.Poly(polynomial, *variables).terms()
               if sum(exponents) <= degree)


def check_orbit():
    z = sp.symbols("z0:4")
    x = sp.symbols("x0:4")
    c, s = sp.Rational(3, 5), sp.Rational(4, 5)
    rotation = sp.eye(4)
    rotation[1, 1], rotation[1, 2] = c, -s
    rotation[2, 1], rotation[2, 2] = s, c
    rotated = dict(zip(x + z, list(rotation * sp.Matrix(x)) + list(rotation * sp.Matrix(z))))
    f = (x[0] + x[1]*z[2] + z[3]**2 + x[2]*z[1]**3
         + z[0]*z[2]**3 + x[1]*z[1]**2*z[2]**3)
    for k in range(6):
        assert sp.expand(taylor(f.xreplace(rotated), z, k)
                         - taylor(f, z, k).xreplace(rotated)) == 0
    print("Relative Taylor jets through order five commute with the exact 3/5–4/5 rotation.")


def check_finite_counterterm():
    # An explicitly signed matrix coefficient sampled on a radial lattice window.
    x = sp.symbols("x0:2")
    z = sp.symbols("z0:2")
    f = 2*x[0] + (x[1]+1)*z[0] + x[0]*z[0]*z[1] + 5*z[0]**3 - z[1]**4
    a = sp.Rational(1, 3)
    centers = list(product(range(-1, 2), repeat=2))
    offsets = list(product(range(-2, 3), repeat=2))
    k = 2
    raw = subtracted = local = 0
    for site in centers:
        values = dict(zip(x, [a * j for j in site]))
        fiber_test = f.xreplace(values)
        jet = taylor(fiber_test, z, k)
        coeffs = {}
        for displ in offsets:
            w = dict(zip(z, [a * j for j in displ]))
            theta = int(sum(j*j for j in displ) <= 2)
            kernel = ((-1) ** ((sum(site)+sum(displ)) % 2)
                      * (7 + 2*site[0] + 3*displ[1] - sum(displ)**2))
            raw += a**4 * kernel * fiber_test.xreplace(w)
            subtracted += a**4 * kernel * (fiber_test - theta*jet).xreplace(w)
            for exponent in product(range(k+1), repeat=2):
                if sum(exponent) <= k:
                    basis = prod(w[v]**j / factorial(j) for v, j in zip(z, exponent))
                    coeffs[exponent] = coeffs.get(exponent, 0) + a**2 * kernel * theta * basis
        for exponent, coefficient in coeffs.items():
            derivative = fiber_test
            for v, j in zip(z, exponent):
                derivative = derivative.diff(v, j)
            local += a**2 * coefficient * derivative.xreplace({v: 0 for v in z})
    assert sp.expand(raw - subtracted - local) == 0
    print("Finite signed diagonal moment identity (D3) verified with a nonconstant center tensor.")


def check_shell_rates():
    # Relative shell weight a^2 R^(k+3-sigma). Use dyadic a=2^-j.
    sigma = 7
    for j in range(1, 16):
        a = Fraction(1, 2**j)
        errors = [sum(a**2 * Fraction(1, 2**i)**(k+3-sigma) for i in range(j+1))
                  for k in (sigma-4, sigma-3, sigma-2)]
        assert errors == [2*a-a**2, (j+1)*a**2, a**2*(2-a)]
    print("Exact dyadic shells give O(a), O(a^2 log(1/a)), O(a^2) at the three orders.")


if __name__ == "__main__":
    check_orbit()
    check_finite_counterterm()
    check_shell_rates()
