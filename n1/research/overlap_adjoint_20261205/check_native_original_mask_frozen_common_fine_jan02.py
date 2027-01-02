"""Exact finite checks of signed route footprint and fixed guard algebra."""
from fractions import Fraction as F
from random import Random
from itertools import combinations
rng=Random(42)
def step(x,s,n):
    i,d=s
    y=list(x);y[i]=(y[i]+d)%n;return tuple(y)
def reads(x,p,n):
    out=set()
    for s in p:
        i,d=s
        y=step(x,s,n)
        out.add((x if d==1 else y,i))
        x=y
    return out
def value(U,x,p,n):
    a=F(1)
    for s in p:
        i,d=s;y=step(x,s,n)
        v=U[(x if d==1 else y,i)]
        a*=v if d==1 else 1/v
        x=y
    return a
def frozen(S,U,V):
    return {e:(V[e] if e in S else U[e]) for e in U}
from itertools import product
n=3
keys=[(x,i) for x in product(range(n),repeat=4) for i in range(4)]
for _ in range(96):
    U={e:F(rng.randrange(1,13),7) for e in keys}
    V={e:F(rng.randrange(1,13),7) for e in keys}
    S=set(rng.sample(keys,24))
    x=tuple(rng.randrange(n) for _ in range(4))
    p=[(rng.randrange(4),rng.choice([-1,1])) for _ in range(12)]
    R=reads(x,p,n)
    U2=dict(U);V2=dict(V)
    for e in keys:
        if e not in R: U2[e]+=1
        if e not in R or e not in S: V2[e]+=1
    assert value(frozen(S,U,V),x,p,n)==value(frozen(S,U2,V2),x,p,n)
    assert frozen(set(),U,V)==U
    V3={e:(V[e] if e in S else U[e]) for e in keys}
    assert frozen(S,U,V3)==V3
    d=[F(rng.randrange(-3,4),7) for j in range(5)]
    q=F(rng.randrange(-20,21),11)
    prod=F(1)
    for v in d:prod*=v
    exp=F(0)
    for r in range(len(d)+1):
        for T in combinations(d,r):
            v=F(1)
            for x in T:v*=x-1
            exp+=v
    assert q*prod==q*exp
print("96 exact signed stored-route, fixed hybrid and optional expansion checks PASS")
