from fractions import Fraction as F
from itertools import combinations
import numpy as np
# Rational arithmetic in finite exterior algebra: verify z'/c equations
# directly, including the sign of the reversed removal pair.
n=4
pairs=list(combinations(range(n),2))
def plus(a,b):
    c=dict(a)
    for x,v in b.items():c[x]=c.get(x,F(0))+v
    return {x:v for x,v in c.items() if v}
def mul(a,b):
    c={}
    for x,u in a.items():
        for y,v in b.items():
            if x&y:continue
            k=sum((y&((1<<i)-1)).bit_count() for i in range(n) if x>>i&1)
            c=plus(c,{x|y:u*v*(-1)**k})
    return c
def act(a,i,create):
    c={}
    for x,u in a.items():
        if bool(x&(1<<i))==create:continue
        c[x^(1<<i)]=u*(-1)**((x&((1<<i)-1)).bit_count())
    return c
def scale(a,k):return {x:k*v for x,v in a.items() if k*v}
def skew(seed):
    X=np.full((n,n),F(0),dtype=object)
    for i,j in pairs:X[i,j]=F((seed+3*i+7*j)%11-5,7);X[j,i]=-X[i,j]
    return X
def as_ext(X):return {(1<<i)|(1<<j):X[i,j] for i,j in pairs}
for t in range(100):
    A,C,Z=skew(t),skew(2*t+3),skew(3*t+7)
    M=np.array([[F((t+i+2*j)%9-4,5) for j in range(n)] for i in range(n)],dtype=object)
    z=as_ext(Z); f=plus(plus({0:F(1)},z),scale(mul(z,z),F(1,2)))
    raw=mul(as_ext(A),f); scalar=F((t%7)-3,11)
    raw=plus(raw,scale(f,scalar))
    for i in range(n):
      for j in range(n):raw=plus(raw,scale(act(act(f,j,False),i,True),M[i,j]))
    for i,j in pairs:raw=plus(raw,scale(act(act(f,i,False),j,False),C[i,j]))
    s=scalar+sum(C[i,j]*Z[i,j] for i,j in pairs)
    zd=A+M@Z+Z@M.T+Z@C@Z
    expected=mul(plus({0:s},as_ext(zd)),f)
    expected={k:v for k,v in expected.items() if v}
    assert raw==expected,(t,raw,expected)
print("PASS: 100 exact complete rational CAR/Riccati identities")
