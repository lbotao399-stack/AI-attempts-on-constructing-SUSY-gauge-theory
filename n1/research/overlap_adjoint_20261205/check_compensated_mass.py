"""Exact single-mode checks for the mass product and mixed-holonomy centering."""
from itertools import product
from math import comb

import sympy as sp


def check_mass_products():
    v = sp.Symbol("v", positive=True)
    checks = 0
    for k in range(1, 8):
        weights = [(-1)**(j+1)*comb(k, j) for j in range(1, k+1)]
        assert sum(weights) == 1
        for degree in range(1, k):
            assert sum(w*j**degree for j, w in enumerate(weights, 1)) == 0
        density = sp.prod((1+j*v)**w for j, w in enumerate(weights, 1))
        leading = sp.diff(density, v, k).subs(v, 0) / sp.factorial(k)
        assert leading == sp.factorial(k-1)
        endpoint = sp.prod(sp.Integer(j)**w for j, w in enumerate(weights, 1))
        for sigma_sq, mass_sq in product((0, sp.Rational(1, 19), sp.Rational(1, 2), 1),
                                         (sp.Rational(1, 97), sp.Rational(1, 11))):
            factors = [sigma_sq+j*mass_sq*(1-sigma_sq) for j in range(1, k+1)]
            value = sp.prod(a**w for a, w in zip(factors, weights))
            assert value >= sigma_sq
            if sigma_sq == 0:
                assert value == endpoint*mass_sq
            checks += 1
    assert sp.factor((1+v)**3*(1+3*v)-(1+2*v)**3) == v**3*(3*v+2)
    return checks


def check_perpendicular_conjugation():
    matrix = sp.Matrix([[0, 2+3*sp.I], [-2+3*sp.I, 0]])
    conjugator = sp.diag(sp.I, -sp.I)
    assert matrix.H == -matrix
    assert conjugator * matrix * conjugator.H == -matrix
    diagonal = sp.diag(2*sp.I, -2*sp.I)
    assert conjugator * diagonal * conjugator.H == diagonal


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    check_perpendicular_conjugation()
    print(f"{check_mass_products()} mass-product checks and all seven leading coefficients passed.")
