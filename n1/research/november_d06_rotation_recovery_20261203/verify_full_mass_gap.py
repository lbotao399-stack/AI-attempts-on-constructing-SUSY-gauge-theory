"""Exact finite checks of the full local free crossing constants."""
from fractions import Fraction as F
from itertools import product
from math import factorial
import sympy as S
b,c,z=S.symbols("b c z")
assert S.expand((c*c-1-(b-c)**2) - (2*b*c-b*b-1))==0
r=0
# Rational admissible cosh and sinh pairs, choose b so sin-space norm S>=0.
for u,b in product([F(2),F(3),F(4),F(5,4),F(7,5)],[F(1),F(3,2),F(2),F(5,2),F(3)]):
    ch=(u+1/u)/2; sh=(u-1/u)/2
    ss=2*b*ch-b*b-1
    if ss<0: continue
    assert sh**2-(b-ch)**2==ss
    d=1/(2*b); cc=(b-ch)/(2*b*sh)
    assert abs(cc)<=d
    r+=1
# Positivity of two-frequency local scalar pair density at all rational endpoints.
n=0
for d,e,x,y in product([F(1,3),F(1),F(2)],[F(1,2),F(3,2)],range(-8,9),range(-8,9)):
    a=d*F(x,8); b=e*F(y,8)
    assert d*e-a*b>=0
    n+=1
assert F(6)*F(1,2)**2*F(1,2)**2*F(factorial(2)*factorial(2),factorial(6))==F(1,480)
assert F(3,2)/factorial(6)==F(1,480)
print("PASS radial coefficient 1/480, Wilson hyperbolic relations",r,"pair positivity",n)
