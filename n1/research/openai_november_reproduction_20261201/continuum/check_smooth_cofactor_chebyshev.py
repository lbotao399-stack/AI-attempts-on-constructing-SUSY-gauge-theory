"""Exact AP changed-pole and original Pfaffian finite-probe controls."""
from fractions import Fraction as Q
import sympy as S
a=Q(5,4); r=Q(2,3); esq=Q(7,48)
assert a*(r+1/r)==a*a+1+esq
for N in (24,36):
    G=lambda t:(r**t-r**(N-t))/(a*(1/r-r)*(1+r**N))
    for t in range(1,N):
        assert (a*a+1+esq)*G(t)==a*(G(t-1)+G(t+1))
        assert a*G(t)-G(t+1)==(r**t*(a-r)+r**(N-t)*(1/r-a))/(a*(1/r-r)*(1+r**N))
        assert G(t-1)-a*G(t)==(r**t*(1/r-a)+r**(N-t)*(a-r))/(a*(1/r-r)*(1+r**N))
    assert (a*a+1+esq)*G(0)-a*(G(1)-G(N-1))==1
# Original 12 degenerate fermionic levels, all original ratios retained:
P=S.prod(S.Symbol('z')-S.Rational(4,5)**j for j in range(-12,13))
assert P.subs('z',S.Rational(2,3))!=0 and P.subs('z',S.Rational(3,2))!=0
# Chebyshev coefficients directly from the scalar half-resolvent.
y,x=S.symbols('y x', real=True)
u=S.Rational(3,5)
eps=(1/u-u)/2
scale=S.sqrt(1+eps**2)
# Exact residual in the generating function (not a visual numeric sum).
z=S.symbols('z')
gen=lambda z:(1-z*z)/(1-2*y*z+z*z)
res=S.I*(gen(-S.I*u)-gen(S.I*u))/(2*scale)
assert S.simplify(res-y/(y*y+eps*eps))==0
print("Exact AP both arc residues, 25 original transfer gaps excluded, Chebyshev identity passed.")
