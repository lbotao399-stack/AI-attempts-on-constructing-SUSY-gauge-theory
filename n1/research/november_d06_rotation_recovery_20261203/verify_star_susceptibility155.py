"""Exact rational integration of conditional IBP for a genuinely interacting spherical fixture.
The simple polynomial density is chosen to permit exact Haar moments, not to model large-beta physics.
Parameterizing log rho as lambda*c+F allows finite tests of every sign including mixed-link residuals.
"""
import sympy as sp
from functools import lru_cache
from fractions import Fraction
x,y=sp.symbols('x y')
def mom(k):
    if k%2:return sp.Integer(0)
    return sp.catalan(k//2)/4**(k//2)   # normalized first-coordinate moment on S^3
def integ(p):
    return sum(c*mom(i)*mom(j) for (i,j),c in sp.Poly(sp.cancel(p),x,y).terms())
rho=2+x*y
Z=integ(rho)
def E(p):return integ(rho*p)/Z
def gamma(f,g):
    return sum((1-z*z)*sp.diff(f,z)*sp.diff(g,z) for z in (x,y))
def L(f):
    return -sum((1-z*z)*sp.diff(f,z,2)-3*z*sp.diff(f,z) for z in (x,y))-gamma(rho,f)/rho
for l,m in [(1,2),(3,5),(4,1)]:
    for a,b in [(1,-1),(1,3),(2,0),(-3,1)]:
        W=a*(1-x)+b*(1-y);Q=l*a*(1-x)+m*b*(1-y)
        U=sum(w*(3*(1-z)-k*(1-z)**2+(sp.diff(rho,z)/rho-k)*(1-z*z)) for w,k,z in ((a,l,x),(b,m,y)))
        assert sp.cancel(L(W)-2*Q+3*(a+b)-U)==0
        assert E(L(W))==0
        assert sp.simplify(2*(E(Q**2)-E(Q)**2)+(E(Q*U)-E(Q)*E(U))-E(gamma(Q,W)))==0
print('PASS: 12 unequal-rate signed-weight interacting S^3xS^3 fixtures, exact Haar integration, generator/first moment/covariance identities. Not an analytic or physical limit proof.')
