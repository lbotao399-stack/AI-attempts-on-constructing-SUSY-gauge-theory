"""Exact nonflat Wilson test of the critical temporal bias and its minority projector."""

from pathlib import Path
import sys

import sympy as sp

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"physical_period"))
from certify_check import adj


def main():
    mass,d = sp.Rational(1,2592),sp.Rational(1,8)
    a = 1+mass+d
    pauli = (sp.Matrix([[0,1],[1,0]]),sp.Matrix([[0,-sp.I],[sp.I,0]]),sp.diag(1,-1))
    gamma = [sp.diag(1,1,-1,-1)] + [sp.zeros(2).row_join(sp.I*p).col_join((-sp.I*p).row_join(sp.zeros(2))) for p in pauli]
    links = [adj(tuple(sp.Rational(v,2) for v in values)) for values in
             ((1,1,1,1),(1,-1,1,1),(1,1,-1,1),(1,1,1,-1))]
    n = 6
    size = 12*n
    eye = sp.eye(12)
    matrix = sp.zeros(size)
    diagonal = sp.zeros(size)
    edge_squares = sp.zeros(size)
    minority = sp.zeros(size)
    scale = [a**min(t,n-t) for t in range(n)]
    for t in range(n):
        at = slice(12*t,12*t+12)
        K = (4+mass)*eye
        for i in range(1,4):
            p = (sp.eye(4)-gamma[i])/2
            rot = links[1+(i-1+t)%3]
            K -= sp.kronecker_product(p,rot)+sp.kronecker_product(sp.eye(4)-p,rot.T)
        matrix[at,at] = K
        remainder = (K+K.H)/2-a*eye
        assert remainder.is_positive_definite
        diagonal[at,at] = remainder
        for direction in (1,-1):
            p = (sp.eye(4)-direction*gamma[0])/2
            projector = sp.kronecker_product(p,sp.eye(3))
            neighbor = (t+direction)%n
            there = slice(12*neighbor,12*neighbor+12)
            rot = links[t%4] if direction==1 else links[neighbor%4].T
            seam = -1 if t+direction!=neighbor else 1
            step = seam*sp.kronecker_product(p,rot)
            b = scale[t]/scale[neighbor]
            matrix[at,there] -= b*step
            edge_squares[at,at] += b*projector/2
            edge_squares[there,there] += b*projector/2
            edge_squares[at,there] -= b*step/2
            edge_squares[there,at] -= b*step.H/2
            before = (t-direction)%n
            cost = a-(b+scale[before]/scale[t])/2
            assert cost>=0
            if direction==1 and 1<=t<n//2:
                assert cost==a-1/a
                minority[at,at] = projector
            diagonal[at,at] += cost*projector
    assert (matrix+matrix.H)/2==diagonal+edge_squares
    assert (diagonal-(a-1/a)*minority).is_positive_definite
    # Independent source on the increasing interval, antiperiodic time seam retained.
    f = minority*sp.Matrix([((i%7)-3)+sp.I*((i%5)-2) for i in range(size)])
    num,den = matrix.to_DM().solve_den(f.to_DM())
    v = num.to_Matrix()/num.domain.to_sympy(den)
    assert ((a-1/a)**2*(v.H*minority*v)[0]-(f.H*f)[0]).expand()<0
    print("Exact biased Wilson form, antiperiodic seam, internal spin sign and compressed inverse passed.")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable certificate assertions")
    main()
