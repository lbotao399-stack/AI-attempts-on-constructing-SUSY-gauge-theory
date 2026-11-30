"""Exact exponents, Gram secant and Wilson pole curvature for the positive-mass comparison."""
from fractions import Fraction as F
import sympy as sp


def check():
    box, tilt, diameter = F(1, 44), F(1, 88), F(1, 100)
    assert F(1, 2)-21*box == box == 2*tilt
    assert min(F(1, 2)-12*box, 1-8*box, F(1, 15)) >= box
    assert min(box-diameter, F(1, 2)-8*box-diameter, F(1, 2)-6*diameter) > tilt
    assert tilt/4 == F(1, 352) and tilt/6 == F(1, 528)
    first = sp.Matrix([[1, 2], [2, 5]])
    second = sp.Matrix([[1, 1], [1, sp.Rational(5, 4)]])/16
    slack = 256*second-first
    assert slack.eigenvals() == {1: 1, 29: 1}
    a, radius2 = sp.symbols('a radius2', positive=True)
    diagonal = a + radius2/2
    cosh_energy = (diagonal**2+1+radius2)/(2*diagonal)
    assert sp.simplify(cosh_energy.diff(radius2).subs(radius2, 0)
                       -(a*a+2*a-1)/(4*a*a)) == 0
    print("Open-box powers, both cutoff exponents, two positive secant eigenvalues and pole curvature passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable certificate assertions")
    check()
