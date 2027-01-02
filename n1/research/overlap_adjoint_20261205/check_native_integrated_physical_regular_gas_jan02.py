"""Exact finite diagnostics: support budget, site recurrence, connected log.
No continuum or physical vacuum lower bound.
"""
from fractions import Fraction as F
from itertools import combinations, product
from random import Random
from math import factorial
rng = Random(17)

def Z(X, a, A):
    z = F(0)
    for k in range(len(A)+1):
        for B in combinations(A,k):
            if all(not X[i]&X[j] for i,j in combinations(B,2)):
                p=F(1)
                for i in B: p*=a[i]
                z+=p
    return z

def mul(a,b,K):
    return [sum((a[j]*b[i-j] for j in range(i+1)),F(0)) for i in range(K+1)]

def ucoeff(X, seq):
    k=len(seq)
    edges=[(i,j) for i,j in combinations(range(k),2) if X[seq[i]]&X[seq[j]]]
    total=0
    for m in range(len(edges)+1):
        for G in combinations(edges,m):
            seen={0}
            for _ in range(k):
                for i,j in G:
                    if i in seen or j in seen: seen.update((i,j))
            if len(seen)==k: total+=(-1)**m
    return total

for _ in range(32):
    V=5
    X=[set(rng.sample(range(V),rng.randint(1,V))) for j in range(5)]
    Q=81 # actual b=1 periodic maximum-metric cover capacity
    u=F(1,4*Q)
    a=[F(rng.randint(-3,3),256*Q*len(X)*3) for _ in X]
    # Conservative weighted budget e^cover<3 for these one-ball components.
    for x in range(V):
        assert sum(abs(a[i])*3 for i in range(len(X)) if x in X[i]) <= u/8
    A=tuple(range(len(X)))
    for x in range(V):
        free=tuple(i for i in A if x not in X[i])
        expected=Z(X,a,free)+sum(a[i]*Z(X,a,tuple(j for j in A if not X[i]&X[j])) for i in A if x in X[i])
        assert Z(X,a,A)==expected
        assert Z(X,a,A)>0
        assert abs(Z(X,a,free)/Z(X,a,A))<=1+u
    assert Z(X,a,A)>= (1+u)**(-V)
    K=4
    z=[F(0)]*(K+1); z[0]=1
    for k in range(1,K+1):
        for B in combinations(A,k):
            if all(not X[i]&X[j] for i,j in combinations(B,2)):
                p=F(1)
                for i in B:p*=a[i]
                z[k]+=p
    q=z.copy();q[0]=0
    qk=[F(1)]+[F(0)]*K
    log=[F(0)]*(K+1)
    for k in range(1,K+1):
        qk=mul(qk,q,K)
        log=[v+F((-1)**(k+1),k)*w for v,w in zip(log,qk)]
    for k in range(1,K+1):
        expected=F(0)
        for seq in product(A,repeat=k):
            p=F(ucoeff(X,seq),factorial(k))
            for i in seq:p*=a[i]
            expected+=p
        assert expected==log[k]
print("32 exact actual-size-budget finite-gas and order-1..4 repeated-cluster checks PASS")
