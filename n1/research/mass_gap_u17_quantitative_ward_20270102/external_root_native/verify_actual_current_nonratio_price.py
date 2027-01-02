"""Deterministic checks of actual algebraic price formulas.
Finite diagnostics, not a native selected physical gate.
"""
from fractions import Fraction as F
import random, math
rng=random.Random(20270102)
def eye(n):return [[F(i==j) for j in range(n)] for i in range(n)]
def add(a,b):return [[x+y for x,y in zip(r,s)] for r,s in zip(a,b)]
def neg(a):return [[-x for x in r] for r in a]
def dot(a,b):return sum((x*y for x,y in zip(a,b)),F(0))
def tr(a):return list(map(list,zip(*a)))
def mm(a,b):return [[dot(r,s) for s in tr(b)] for r in a]
def inv(a):
    n=len(a); a=[list(r)+[F(i==j) for j in range(n)] for i,r in enumerate(a)]
    for i in range(n):
        p=next(k for k in range(i,n) if a[k][i])
        a[i],a[p]=a[p],a[i]
        t=a[i][i]; a[i]=[x/t for x in a[i]]
        for j in range(n):
            if j!=i:
                t=a[j][i]; a[j]=[x-t*y for x,y in zip(a[j],a[i])]
    return [r[n:] for r in a]
for _ in range(300):
    # Two physical sites, full 3-color window. A0=scalar site matrix x I3.
    n=6; u=F(rng.randrange(1,5),7)
    A0=[[F((3 if i//3==j//3 else 1))*F(i%3==j%3)+u*F(i==j) for j in range(n)] for i in range(n)]
    x,y,z=[F(rng.randrange(-3,4),100) for i in range(3)]
    adj=[[F(0),-z,y],[z,F(0),-x],[-y,x,F(0)]]
    E1=[[F(0) if i//3==j//3 else adj[i%3][j%3]*(1 if i//3==0 else -1) for j in range(n)] for i in range(n)]
    E2=[[F(rng.randrange(0,10),10000) if i==j else F(0) for j in range(n)] for i in range(n)]
    E=add(E1,E2)
    R0=inv(A0); R=inv(add(A0,E))
    first=mm(mm(R0,E1),R0)
    assert sum(first[i][i] for i in range(3))==0
    rhs=add(mm(mm(R0,E),R0),neg(mm(mm(mm(mm(R0,E),R),E),R0)))
    assert add(R0,neg(R))==rhs
for _ in range(1000):
    r=rng.uniform(1e-6,1)
    x=-2*math.log(math.sin(r)/r)
    assert 0<=x<=.4*r*r+1e-10
    p=rng.random(); assert abs(math.expm1(-p*x))<=p*x
    assert abs(math.expm1(p*x))<=p*x*math.exp(p*x)+1e-14
# Actual lifted tail selection counts both excluded once, retained selector
# price is two factors of t even when a route winds; compact curvature cap.
for _ in range(1000):
    R=rng.randrange(15); ell=[rng.randrange(40),rng.randrange(40)]
    cut=ell[0]<=R and ell[1]<=R
    tail=ell[0]>R or ell[1]>R
    assert cut != tail
    a=2.2; rsel=2.; t=1e-6
    c=[math.exp(-a*x) for x in ell]
    d=[rng.randrange(x+1) for x in ell]
    curv=[min(2,t*math.exp(x/rsel))*rng.random() for x in d]
    pair=abs(c[0]*c[1]*curv[0]*curv[1]/2)
    assert pair<=t*t/2*math.exp(-(a-1/rsel)*sum(ell))+1e-50
print('PASS 300 exact complete-color resolvent identities; 1000 Haar analytic price; 1000 actual two-lift retained tail prices')
