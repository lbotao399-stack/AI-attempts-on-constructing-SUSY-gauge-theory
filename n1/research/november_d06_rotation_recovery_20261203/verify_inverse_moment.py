#!/usr/bin/env python3
"""Exact finite scalar/crossover tests, not a proof of Wilson uniformity."""
from fractions import Fraction as F
import sympy as S


def exponents():
    for d in (1,4):
        for p in (F(1,4), F(1,2), F(3,4), F(1), F(2), F(3), F(33*d,43)):
            E=-F(11,10)*(1-p/d)+p/(3*d)
            assert (E<0)==(p<F(33*d,43))
            if p==F(33*d,43):
                assert E==0
            x=S.Rational(1,32)
            B=S.Integer(4)
            L=B*x**d
            p_=S.Rational(p.numerator,p.denominator)
            X=(L/B)**S.Rational(1,d)
            assert X==x
            assert S.simplify(B*X**(d-p_)-L*X**(-p_))==0
            assert S.simplify(L*X**(-p_)-B**(p_/d)*L**(1-p_/d))==0
    assert -F(11,10)*(1-F(3,4))+F(3,12)==-F(1,40)


def finite_cone_shell():
    # Rational cone-supported finite spectral atoms with h=0 tie at k=0,
    # and a noncone tie at k!=0. d=4,p=3 test (not a measured spectral law).
    d,p=4,3
    B=F(3)
    a=F(1,2**16)
    m=F(1,2**18) # true mesh 1/N <= a
    x=F(1,16)
    L=B*x**d
    ell=F(1,4)
    tied=[(F(0),F(0),B*a**d/2),(F(0),F(1),F(5,7))]
    atoms=tied+[(x/2**j,x/2**(j+1),B*(x/2**j)**d/4) for j in range(1,12)]
    atoms+= [(ell,F(0),L/2),(ell,3*ell,F(1,2))]
    cone=[(h,k,v) for h,k,v in atoms if k<=h]
    assert cone[0] == tied[0] and tied[1] not in cone
    for q in sorted(set([a,x,ell]+[h for h,k,v in cone])):
        cum=sum(v for h,k,v in cone if h<=q)
        assert cum<=min(L,B*(q+m)**d) if q>=a else cum<=L
    low=sum(v/(h+a)**p for h,k,v in cone if h<=a)
    assert low<=B*a**(d-p)
    mid=sum(v/(h+a)**p for h,k,v in cone if a<h<=x)
    # Descending shell geometric sum: ratio 2^{-(d-p)}.
    assert mid<=B*2**p*x**(d-p)/(1-F(1,2)**(d-p))
    hi=sum(v/(h+a)**p for h,k,v in cone if x<h<=ell)
    assert hi<=L*x**(-p)


if __name__=='__main__':
    exponents(); finite_cone_shell()
    print('PASS exact 14 fractional crossover/range tests, third inverse cone exponent -1/40, physical mesh floor and zero-gap tie/shell finite budget.')
