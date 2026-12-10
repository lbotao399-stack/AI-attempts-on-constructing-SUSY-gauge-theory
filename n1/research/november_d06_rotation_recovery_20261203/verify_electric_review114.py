"""Independent exact Haar integral check on the repeated-edge, two-cut sewing.
SU(2)=unit quaternions; Q=sum D_a^2=(1/4) Delta_S3. No sampling.
The site weight is deliberately not constant; both outer links are fixed.
"""
import sympy as s
from math import prod, factorial
from functools import lru_cache
x = s.symbols("w x y z")
w,u,v,z=x
@lru_cache(None)
def moment(m):
    if any(k%2 for k in m): return 0
    return s.Rational(prod(prod(range(1,k,2)) for k in m),prod(range(4,4+sum(m),2)))
def avg(f):
    return sum(c*moment(m) for m,c in s.Poly(f,*x).terms())
def euler(f):
    return sum(t*s.diff(f,t) for t in x)
def Q(f):
    return (sum(s.diff(f,t,2) for t in x)-euler(euler(f))-2*euler(f))/4
def grad(f,g):
    return (sum(s.diff(f,t)*s.diff(g,t) for t in x)-euler(f)*euler(g))/4
# Outer links two noncommuting quaternion units. K_+(h,U),K_-(U,g).
plus, minus = u,v
T=plus+minus
C=3+u+u*v+w*z+v**2
def coeff_avg(a,j):
    return 0 if j<0 else avg(a*T**j)/factorial(j)
def check(n):
    lhs=coeff_avg(C*grad(plus-minus,plus-minus),n-2)
    pure=2*coeff_avg(C*(grad(plus,plus)+grad(minus,minus)),n-2)
    drift=2*coeff_avg(C*Q(T),n-1)
    hess=-coeff_avg(Q(C),n)
    trace=s.Rational(3,4)*coeff_avg(C*T,n-1)
    rhs=pure+drift+hess+trace
    assert lhs==rhs,(n,lhs,rhs)
    wrongorient=coeff_avg(C*grad(T,T),n-2)
    return (lhs,hess,trace,lhs-wrongorient)
rows=[check(n) for n in range(9)]
assert all(any(r[j]!=0 for r in rows) for j in range(4))
print("PASS repeated-edge full two-cut sewing at beta^0..8 after multiplying by 4 beta. Nonconstant site and noncommuting endpoints; wrong opposite-side orientation, omitted site Hessian, or omitted trace each fails.")
print("order 2, (literal, Hessian contribution, trace contribution, wrong-orientation discrepancy):",rows[2])
