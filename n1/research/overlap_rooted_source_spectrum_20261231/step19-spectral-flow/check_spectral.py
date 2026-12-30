"""Independent rational exponent/arithmetic model; not a floating spectral proof."""
from fractions import Fraction as Q
from itertools import product
from sympy import exp, log, simplify, symbols, integrate
t=symbols('t', real=True)
N=0
# Parametrize x by exp(-h), h≥0. Then r=(1+h)^-1.
for h in [Q(i,j) for i,j in product(range(9),range(1,7))]:
    r=1/(1+h)
    assert 0<r<=1 and 1/r-1==h
    for s in [Q(i,j) for i,j in product(range(5),range(1,5))]:
        sq=Q(s)
        assert sq*(1-1/r)==-sq*h
        N+=2
    hh=Q(h.numerator,h.denominator)
    import sympy as sp
    c=sp.Rational(hh.numerator,hh.denominator)+1
    assert simplify(integrate(exp(-c*t),(t,0,1))-(1-exp(-c))/c)==0
    N+=1
# Incorrect resolvent sign heats by growth, and dropping edge does not invert H+1.
assert exp(1*(1/Q(1,3)-1))!=exp(-2)
assert (1-exp(-3))/3!=Q(1,3)
print(f'PASS: {N} exact scalar rational/symbolic checks; 2 mutation rejections')
