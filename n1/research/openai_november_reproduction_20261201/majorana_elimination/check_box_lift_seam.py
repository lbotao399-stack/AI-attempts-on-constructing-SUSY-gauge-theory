"""Exact noncommuting exterior-order and reciprocal seam checks."""
from itertools import combinations

import sympy as sp


def exterior(matrix, degree):
    subsets = list(combinations(range(matrix.rows),degree))
    return sp.Matrix([[matrix.extract(i,j).det() for j in subsets] for i in subsets])


def positive_semidefinite(matrix):
    return all(matrix.extract(i,i).det() >= 0 for degree in range(1,matrix.rows+1)
               for i in combinations(range(matrix.rows),degree))


def check_occupation_order():
    a = sp.Rational(1,16)
    row = sp.Matrix([1,1,0,0])
    projection = row*row.T/2
    b = sp.diag(2,3,4,5)
    assert b*projection != projection*b
    lifted = b+2*a*projection
    for degree in range(1,5):
        before = exterior(b,degree)
        after = exterior(lifted,degree)
        assert positive_semidefinite(after-before)
        # b>=2I and this update has rank one.
        assert positive_semidefinite((1+a)*before-after)
    print("Noncommuting mass update satisfies both bounds on all occupation sectors")


def check_seam():
    a = sp.Rational(1,16)
    extent = 8
    projection = sp.diag(sp.ones(4)/4,sp.ones(4)/4)
    mass_matrix = (1-a)*sp.eye(extent)+2*a*projection
    hop = sp.zeros(extent)
    for i in range(extent-1):
        hop[i,i+1] = 1
    # The forward determinant is affine in z by rank one of the seam row.
    without = (mass_matrix-hop).det()
    hop[-1,0] = 1
    with_period = (mass_matrix-hop).det()
    slope = with_period-without
    assert projection**2 == projection
    assert projection*(hop+hop.T) != (hop+hop.T)*projection
    root = -without/slope
    # exp(a*N/32) <= 1/(1-a*N/32)
    radius = 1/(1-a*extent/32)
    assert abs(root)>radius or abs(root)<1/radius
    for z in (1,-1,2,sp.Rational(1,2)):
        first, second = hop.copy(), hop.T.copy()
        first[-1,0] = z
        second[0,-1] = sp.Rational(1,z)
        det = (mass_matrix-first).det()*(mass_matrix-second).det()
        assert det == (without+z*slope)*(without+slope/sp.Rational(z))
        if z in (-1,1):
            assert without+z*slope>0
    print("Eight sites, two Neumann boxes, seam Laurent identity and rational annulus passed")


if __name__ == "__main__":
    check_occupation_order()
    check_seam()
