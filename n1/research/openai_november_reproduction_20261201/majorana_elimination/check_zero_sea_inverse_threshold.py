"""Exact companion calculations for the two-parallel-color mass-zero stratum."""

from fractions import Fraction as F
from itertools import product

import sympy as sp


def check_frame():
    x, y, z = sp.symbols("x y z", real=True)
    lie = sp.Matrix([[0,-z,y], [z,0,-x], [-y,x,0]])
    eye = sp.eye(3)
    # Cayley coordinates have derivative equal to the Lie algebra increment.
    cayley = sp.simplify((eye + lie/2)*(eye - lie/2).inv())
    zero = {x:0, y:0, z:0}
    for sign in (-1, 1):
        reference = sp.diag(sign,sign,1)
        hop = sign*reference*cayley
        assert sp.simplify(hop.T*hop) == eye
        skew = (hop-hop.T)/2
        wilson = eye-(hop+hop.T)/2
        for variable in (x, y, z):
            assert wilson[:2,:2].diff(variable).subs(zero) == sp.zeros(2)
        projected = skew[:2,:2]
        assert projected.diff(x).subs(zero) == projected.diff(y).subs(zero) == sp.zeros(2)
        assert projected.diff(z).subs(zero) == sp.Matrix([[0,-1],[1,0]])
        for point in ((F(1,3),F(-1,7),F(1,8)), (F(-1,9),F(2,5),F(1,10))):
            rotation = cayley.subs(dict(zip((x,y,z),point)))
            denom = 1 + sum(a*a for a in point)/4
            for j in range(3):
                discrepancy = rotation[:,j]-eye[:,j]
                assert discrepancy.dot(discrepancy)*denom == sum(a*a for k,a in enumerate(point) if k!=j)


def check_clifford():
    s1 = sp.Matrix([[0,1],[1,0]])
    s2 = sp.Matrix([[0,-sp.I],[sp.I,0]])
    s3 = sp.diag(1,-1)
    gamma = [sp.kronecker_product(s1,sp.eye(2))] + [
        sp.kronecker_product(s2,s) for s in (s1,s2,s3)]
    plane = sp.Matrix([[0,-1],[1,0]])
    for values in ((2,-1,0,3), (0,1,1,-2), (3,0,0,0), (0,0,0,0)):
        spin = sum((v*g for v,g in zip(values,gamma)),sp.zeros(4))
        leading = sp.kronecker_product(plane,spin)
        assert (leading.H*leading).applyfunc(sp.expand) == sum(v*v for v in values)*sp.eye(8)
        assert leading.det() == sum(v*v for v in values)**4


def check_shells():
    for n in (36,39,42,45,48):
        v = n**4
        k = 3*v+1
        threshold = F(9*v+5,8)
        assert 8*threshold == 3*k+2 == 3*k-2+4
        assert threshold < F(k-1,2)
        for q in (threshold - F(1,10),threshold):
            for power in (2*k-2-4*q, 2*k-6-4*q, 2*k-6):
                assert power > 0
            first = 2*(2*k-2-4*q) + k-4*q
            assert first == 5*k-4-12*q > 0
            assert (2*k-6-4*q)+(k+8-4*q) == (2*k-6)+(k+8-8*q) == 3*k+2-8*q
        assert k-1 == 3*v
    # For flat commuting sectors all zeros require a corner momentum and an even nonpositive mass.
    for corners in product((0,2), repeat=4):
        mass = -sum(corners)
        assert mass == 0 or mass <= -2


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_frame()
    check_clifford()
    check_shells()
    print("Two signed frame charts, four eight-spin Clifford determinants,"
          " five physical shell thresholds and sixteen corner masses passed.")
