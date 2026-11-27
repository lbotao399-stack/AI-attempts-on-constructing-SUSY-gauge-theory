from fractions import Fraction as F
from itertools import product
import sympy as s
from math import comb
# Actual identity N6 AP normalized bare mass, exact free compressed values.
m=-F(1,5184)
co=[F(1),F(1,2),F(-1,2),F(-1),F(-1,2),F(1,2)]
t=F(0)
for qq in product(co,repeat=3):
 d=m+1+sum(1-c for c in qq); b=d*d+1+sum(1-c*c for c in qq)
 assert b*b>3*d*d
 t+=2*((3*d*d-2*b)/(b*b-3*d*d)-1/b)/1296
assert -1<t<0 and t*(1+t)!=0
# An actual rational Euler spin orientation / SO(3) adjoint update.
w,x=F(3,5),F(4,5)
R=s.Matrix([[1,0,0],[0,w*w-x*x,-2*w*x],[0,2*w*x,w*w-x*x]])
delta=R-s.eye(3)
assert delta.det()==0
assert delta.adjugate()==R.T+R+(1-s.trace(R))*s.eye(3)
T=s.Rational(t.numerator,t.denominator)
b=(s.eye(3)-T*delta).det()
assert b==1+T*(1+T)*(3-s.trace(R)) and 0<b<1
assert comb(11,4)-comb(9,4)==204 and comb(10,3)==120
print('exact AP free compressed t sign',float(t),'quartic coefficient nonzero', t*(1+t)!=0)
print('actual one-link positive Pf ratio control',float(b*b))
print('joint degree<=7 real/exact algebraic oracle',204,120)
