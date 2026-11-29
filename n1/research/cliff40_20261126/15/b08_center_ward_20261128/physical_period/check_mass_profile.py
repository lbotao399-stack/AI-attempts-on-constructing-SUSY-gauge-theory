"""Exact two-site mass polynomial and original cofactor on the free thermal 3^4 lattice."""
from fractions import Fraction as F
from itertools import product
from math import comb

import sympy as sp


def propagator(a, displacement, spin):
    # The positive and negative spatial momenta have opposite sine numerator.
    # Only the time Clifford matrix survives at equal spatial positions.
    result=F(0)
    for n in range(4):
        b=1+a+F(3*n,2)
        for angle in (1,3,5):  # momenta angle*pi/3
            def cosine(integer):
                return (F(1),F(1,2),F(-1,2),F(-1),F(-1,2),F(1,2))[integer%6]
            c=cosine(angle)
            cd=cosine(angle*displacement)
            sd_s=(cosine((displacement-1)*angle)-cosine((displacement+1)*angle))/2
            denominator=b*b+1-2*b*c+F(3*n,4)
            result+=comb(3,n)*2**n*((b-c)*cd+spin*sd_s)/denominator
    return result/81


def main():
    a=F(1,2592)
    eigenblocks={}
    for spin in (-1,1):
        eigenblocks[spin]=sp.Matrix(2,2,lambda i,j:sp.Rational(propagator(a,i-j,spin)))
    assert eigenblocks[-1]==eigenblocks[1].T
    x,y=sp.symbols('x y',real=True)
    anchor=sp.Rational(a)
    change=sp.diag(x-anchor,y-anchor)
    plus=sp.eye(2)+change*eigenblocks[1]
    determinant=plus.det().expand()
    assert determinant==(sp.eye(2)+change*eigenblocks[-1]).det().expand()
    # Spin multiplicity two for each sign, three colours, then the oriented square root.
    polynomial=sp.Poly(determinant**6,x,y)
    assert len(polynomial.terms())==49 and all(w>0 for w in polynomial.coeffs())
    assert polynomial.eval({x:anchor,y:anchor})==1
    q_squared=1-10*anchor/(8+anchor)**2
    # The adjugate gives the full local inverse even when the other sites stay dynamical.
    numerator=eigenblocks[1]*plus.adjugate()
    for first,second in product((anchor,-anchor),repeat=2):
        at={x:first,y:second}
        minus_first,minus_second=int(bool(first<0)),int(bool(second<0))
        flipped=minus_first+minus_second
        ratio=polynomial.eval(at)
        assert ratio**2<=q_squared**(6*flipped)
        alternating=sum(value*anchor**(i+j)*(-1)**(minus_first*i+minus_second*j)
                        for (i,j),value in polynomial.terms())
        assert ratio==alternating
        for i,j in product(range(2),repeat=2):
            cofactor=(determinant**5*numerator[i,j]).subs(at)
            assert anchor**2*cofactor**2<=q_squared**max(0,6*flipped-1)
    print('49 positive two-site mass coefficients, four Fourier evaluations, and 16 coordinate cofactors passed.')


if __name__=='__main__':
    main()
