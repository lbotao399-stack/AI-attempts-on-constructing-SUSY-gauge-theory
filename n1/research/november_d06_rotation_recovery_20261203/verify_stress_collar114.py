#!/usr/bin/env python3
"""Exact finite conditional score & common parity slab bookkeeping.
Finite positive Markov chain and explicit transfer eigenvalues are fixtures,
not the original 4D Wilson gauge measure."""
from fractions import Fraction as Q
from itertools import product
from random import Random
rng=Random(11404)
checks=nontriv=0
for trial in range(8):
    n=8
    configs=list(product((0,1),repeat=n))
    w0=[Q(rng.randint(1,12),rng.randint(1,7)) for _ in range(n)]
    w1=[Q(rng.randint(1,12),rng.randint(1,7)) for _ in range(n)]
    def wt(c):
        v=Q(1)
        for i in range(n):
            v*=w0[i] if c[i]==c[(i+1)%n] else w1[i]
        return v
    raw={c:wt(c) for c in configs}
    Z=sum(raw.values());w={c:v/Z for c,v in raw.items()}
    X1={0,1};X2={4,5}
    def proj(f,I):
        O=tuple(i for i in range(n) if i not in I)
        p={};v={}
        for c in configs:
            key=tuple(c[i] for i in O)
            p[key]=p.get(key,0)+w[c]
            v[key]=v.get(key,0)+w[c]*f(c)
        return {c:v[tuple(c[i] for i in O)]/p[tuple(c[i] for i in O)] for c in configs}
    f=lambda c:Q(c[0]*2+c[1]-1)
    B=lambda c:Q(c[4]-2*c[5])
    g=proj(f,X1);h=proj(B,X2)
    # g reads only the two neighbors (2,7), and h the analogous hollow collar.
    for pred,collar in [(g,(2,7)),(h,(3,6))]:
        d={}
        for c in configs:
            key=tuple(c[i] for i in collar)
            assert pred[c]==d.setdefault(key,pred[c])
        assert len(set(pred.values()))>1
        nontriv+=1
    assert sum(w[c]*(f(c)-g[c])*(B(c)-h[c]) for c in configs)==0
    assert sum(w[c]*(f(c)-g[c])*g[c] for c in configs)==0
    checks+=2

from math import prod
parity=maskchecks=padding=0
for trial in range(16):
    lam=[Q(4,3),Q(1),Q(2,3),Q(1,4)]
    N=24;d0=2;L=1+trial%3;d=d0+2*L
    Z=sum(v**N for v in lam)
    # Hermitian or skew-Hermitian real matrices, identical parity.
    ep=1 if trial%2==0 else -1
    A=[[Q(0) for j in lam] for i in lam]
    B=[[Q(0) for j in lam] for i in lam]
    for i in range(len(lam)):
        for j in range(i+1):
            if i==j and ep==-1:continue
            A[i][j]=Q(rng.randint(-6,6),rng.randint(1,8))
            B[i][j]=A[i][j]+Q(rng.randint(-3,3),1000)
            A[j][i]=ep*A[i][j];B[j][i]=ep*B[i][j]
    padded=[[lam[i]**L*lam[j]**L*A[i][j] for j in range(len(lam))] for i in range(len(lam))]
    R=[[padded[i][j]-B[i][j] for j in range(len(lam))] for i in range(len(lam))]
    def measure(M,d):
        out={}
        for i in range(len(lam)):
            for j in range(i,len(lam)):
                a,b=lam[i],lam[j];q=b/a
                out[i,j]=a**(N-2*d)*M[i][j]**2/Z*(Q(1,2) if i==j else 1)
        return out
    w0=measure(A,d0);wa=measure(padded,d);wb=measure(B,d);wr=measure(R,d)
    for i,j in wa:
        q=lam[j]/lam[i]
        assert wa[i,j]==q**(d-d0)*w0[i,j]
        assert q**(-d-1)*wa[i,j]==q**(-d0-1)*w0[i,j]
        padding+=1
    # signed source trace at separation d, both arcs and degenerate half weight.
    cr=sum(lam[i]**(N-2*d)*R[i][j]*R[j][i]/Z
            for i in range(len(lam)) for j in range(len(lam)))
    arc=sum(v*(1+(lam[j]/lam[i])**(N-2*d)) for (i,j),v in wr.items())
    assert ep*cr==arc>=sum(wr.values())>=0
    parity+=1
    # TV^2 upper follows from weighted Cauchy and 2(a²+b²).
    for M in [set(wa),{(i,j) for i,j in wa if i<j},{(0,1),(1,2)}, {(0,0)}]:
        diff=sum(abs(wa[k]-wb[k]) for k in M)
        assert diff**2<=2*(sum(wa[k]+wb[k] for k in M))*sum(wr[k] for k in M)
        maskchecks+=1
print(f"PASS: {checks} exact separated conditional identities, {nontriv} nonconstant hollow predictors; {parity} signed parity two-arc traces, {padding} same-basis padding identities, {maskchecks} TV mask comparisons")
