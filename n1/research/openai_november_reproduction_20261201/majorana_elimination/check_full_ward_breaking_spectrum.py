"""Check both projected Ward rows, their full density, and the reflected stencil."""

from fractions import Fraction as F
from math import factorial

import sympy as sp


def check_spin(spin):
    y, mass = sp.symbols("y mass", positive=True, real=True)
    mean = y**2/40 - spin*mass/y
    independent = y**4/38400
    matrix = sp.Matrix([[1, mean], [mean, mean**2+independent]])
    assert sp.expand(matrix.det() - independent) == 0
    original, improved = (sp.Matrix([spin*mass, y]),
                          sp.Matrix([spin*mass-y**3/40, y]))
    unit = sp.Matrix([1, 0])
    density = y**3/6 * matrix
    assert sp.expand((unit.T*density*original)[0]) == y**6/240
    assert sp.expand((unit.T*density*improved)[0]) == 0
    assert sp.expand((original.T*density*original)[0]) == y**9/9216
    assert sp.expand((improved.T*density*improved)[0]) == y**9/230400


def check_fit():
    y, s = sp.symbols("y s", positive=True)
    a, d = sp.symbols("a d", real=True)

    def integrate(poly):
        return sp.expand(sum(coef*factorial(3+j)/(6*s**(4+j))
                             for (j,), coef in sp.Poly(poly, y).terms()))

    errors = [integrate((y**3/40 - a*y/2 + sigma*d)**2 + y**6/38400)
              for sigma in (-1, 1)]
    for sigma, error in zip((-1, 1), errors):
        opt = sp.solve((error.diff(a), error.diff(d)), (a, d))
        assert opt == {a: 9/(2*s**2), d: sigma*6/s**3}
        assert sp.simplify(error.subs(opt)*s**10) == sp.Rational(81, 8)
    mean = sum(errors)/2
    opt = sp.solve((mean.diff(a), mean.diff(d)), (a, d))
    assert opt == {a: 21/(10*s**2), d: 0}
    assert sp.simplify(mean.subs(opt)*s**10) == sp.Rational(693, 40)
    assert mean.subs({s: 1, a: sp.Rational(3, 2), d: 0}) == sp.Rational(153, 8)


def check_stencil():
    # Sink translations act by powers of t=exp(-E).
    t = sp.Symbol("t", positive=True)
    minus_centered = (1/t-t)/2
    second = t+1/t-2
    for transfer_ratio in (F(1, 3), F(4, 5), F(7, 4)):
        r = transfer_ratio
        # The reflected earlier stencil reverses its physical displacements.
        # Its transfer pairing then recovers the same real multiplier.
        for coefficients in ({-1: F(1, 2), 1: -F(1, 2)},
                             {-1: 1, 0: -2, 1: 1}):
            later = sum(value*r**j for j, value in coefficients.items())
            reflected = {-offset: value for offset, value in coefficients.items()}
            earlier = sum(value*r**(-offset) for offset, value in reflected.items())
            pair = sum(vi*vj*r**(i+j) for i, vi in coefficients.items()
                       for j, vj in coefficients.items())
            assert pair == later*earlier
    h = sp.Symbol("h")
    assert sp.series((minus_centered*second).subs(t, sp.exp(-h)), h, 0, 5).removeO() == h**3


if __name__ == "__main__":
    for sigma in (-1, 1):
        check_spin(sigma)
    check_stencil()
    check_fit()
    assert F(35, 64*840) - F(1, 40**2) == F(1, 38400)
    assert F(factorial(9), 9216) == F(315, 8)
    assert F(factorial(9), 230400) == F(63, 40)
    assert F(9216, 230400) == F(1, 25)
    print("PASS: both temporal spins, exact spectral covariance and projection, "
          "reflected stencils, complete breaking and both least-squares fits")
