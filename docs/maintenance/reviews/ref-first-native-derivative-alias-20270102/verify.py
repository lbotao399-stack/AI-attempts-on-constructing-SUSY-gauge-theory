from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random
from math import isqrt
# Actual rough copied fallback mean example (L=3,J=6,P=26).
L=3;J=6;P=(J+3)*L-1
offset=Counter({0:1})
for _ in range(J):
    nxt=Counter()
    for a,w in offset.items():
        for v in (-1,0,1):nxt[a+v]+=w
    offset=nxt
coarse=Counter()
for a,w in offset.items():coarse[(a+1)//3]+=w
assert coarse==Counter({-2:7,-1:161,0:393,1:161,2:7})
rho=F(coarse[0]**3,3**(3*J));cos=-rho/(1-rho)
assert -F(1,2)<cos<0 and rho+(1-rho)*cos==0
def ph(p):
    return next((1 if a>0 else -1 for a in p if a!=0),0)
n=Counter();d=Counter()
for u in product(range(-P,P+1),repeat=3):
    x=ph(tuple((a+1)//3 for a in u));n[abs(x)]+=1
    for j in range(3):
        if u[j]<P:
            v=list(u);v[j]+=1;y=ph(tuple((a+1)//3 for a in v));d[abs(x-y)]+=1
assert n[1]==148850 and d[1]==54 and d[2]==2950
assert n[1]<(2*P+1)*(d[1]+d[2])
assert 2*(1+cos)>1 # chord(2θ)^2/chord(θ)^2 > 1
print('PASS exact rough fallback mean zero, actual eligible ratio < 53; not a measured global-minimum mean claim')

# Exact SU(2) quaternion strike identities, respecting multiplication order.
# qvec=(real,i,j,k) in a fixed Hamilton basis.
def mul(a,b):
    x,y,z,w=a;p,q,r,s=b
    return (x*p-y*q-z*r-w*s,x*q+y*p+z*s-w*r,x*r-y*s+z*p+w*q,x*s+y*r-z*q+w*p)
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def neg(a):return tuple(-x for x in a)
def inv(a):return (a[0],)+tuple(-x for x in a[1:])
def unit(v):
    z=sum(x*x for x in v);return ((1-z)/(1+z),)+tuple(2*x/(1+z) for x in v)
rand=Random(51);n=0
for _ in range(200):
    u=unit(tuple(F(rand.randrange(-5,6),7) for _ in range(3)))
    v=unit(tuple(F(rand.randrange(-4,5),9) for _ in range(3)))
    T=(F(0),)+tuple(F(rand.randrange(-5,6),7) for _ in range(3))
    # Positive physical left derivative T u; negative inverse derivative -u^{-1} T.
    left=neg(mul(mul(inv(u),T),u))
    assert mul(left,inv(u))==neg(mul(inv(u),T))
    # Actual hard product right tangent with independent left A,B
    A=T;B=(F(0),F(0),F(1),F(0))
    dt=add(mul(mul(A,u),v),mul(mul(u,B),v))
    assert mul(dt,inv(mul(u,v)))==add(A,mul(mul(u,B),inv(u)))
    # Physical noise N=W Q^-1, right Q tangent B: derivative -N B.
    W=v;Q=u;D=mul(W,inv(Q))
    assert mul(W,neg(mul(inv(Q),B)))==neg(mul(D,B))
    n+=3
print(f'PASS {n} exact noncommuting signed/MID/noise first-strike identities')
