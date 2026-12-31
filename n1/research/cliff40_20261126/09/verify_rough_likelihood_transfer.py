"""Exact finite control of fixed-tag likelihood transfer and anchored log algebra."""
from fractions import Fraction as Q
from itertools import product
import sympy as s
z=s.symbols('z')
cases=0
# Deliberately include a zero-likelihood tag; only noise ratio is divided.
for a,b in product(range(1,6),repeat=2):
    p=[Q(a,a+b),Q(b,a+b),Q(0)]
    R=[Q(2,3),Q(5,2),Q(7)]
    F=[1+2*z+z*z,1-z+3*z*z,1+99*z]
    Z0=sum(s.Rational(x)*f for x,f in zip(p,F))
    ZR=sum(s.Rational(x*y)*f for x,y,f in zip(p,R,F))
    A=s.cancel(ZR/Z0);A0=A.subs(z,0)
    assert A0>0
    assert s.cancel(ZR/ZR.subs(z,0)-(Z0/Z0.subs(z,0))*(A/A0))==0
    # Exact fixed total grade log coefficients, including denominator contact.
    for k in (1,2,3):
        lhs=s.diff(s.log(ZR/ZR.subs(z,0)),z,k).subs(z,0)
        rhs=s.diff(s.log(Z0/Z0.subs(z,0))+s.log(A/A0),z,k).subs(z,0)
        assert s.simplify(lhs-rhs)==0
    cases+=1
# Exact SU(2) chord/trace ratio on rational unit quaternions (one U(1) subgroup).
def unit(t):
    return (1-t*t)/(1+t*t), 2*t/(1+t*t)
def cmul(u,v):return (u[0]*v[0]-u[1]*v[1],u[0]*v[1]+u[1]*v[0])
def inv(u):return (u[0],-u[1])
def price(u):return 1-u[0]
noise=0
for a,b,c in product(range(1,5),repeat=3):
    V,V0,P=unit(Q(a,7)),unit(Q(b,9)),unit(Q(c,11))
    u,v=cmul(V,inv(P)),cmul(V0,inv(P))
    # log ratio βp (old price-new price) = βp Re tr((V−V0)P^-1)/2.
    assert price(v)-price(u)==cmul((V[0]-V0[0],V[1]-V0[1]),inv(P))[0]
    assert (price(v)-price(u))**2 <= 4*2*price(cmul(V,inv(V0)))
    noise+=1
# Actual single-link flag crossing on a sufficiently large nonwrapping local torus
# (finite geometry fixture; production chart margin is stronger).
N=4;sites=list(product(range(N),repeat=4));o=(0,0,0,0);axis=1
def step(x,k,sgn=1):
    y=list(x);y[k]=(y[k]+sgn)%N
    return tuple(y)
def flags(t,u):
    one=(Q(1),Q(0));flag=set()
    def edge(x,k):return u if (x,k)==(o,axis) else one
    for x in sites:
        for i,j in __import__('itertools').combinations(range(4),2):
            xi,xj=step(x,i),step(x,j)
            p=cmul(cmul(cmul(edge(x,i),edge(xi,j)),inv(edge(xj,i))),inv(edge(x,j)))
            if 2*price(p)>t*t:flag.update([x,xi,xj,step(xi,j)])
    return flag
# t defined by rational old quaternion chord²; compare squared threshold exactly.
u0=unit(Q(1,7));u1=unit(Q(1001,7000))
# squared comparison using sqrt sympy exact.
t=s.sqrt(s.Rational(2*price(u0)))
assert flags(t,u0)==set()
assert len(flags(t,u1))>0
print(f"PASS: {cases} exact positive-law quotient and ordered coefficient controls; {noise} SU(2) noise log ratios; strict one-link flag crossing")
