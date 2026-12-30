"""Independent finite polynomial audit for simultaneous ordered current-pair contact repair.
No interacting limit, no measured-source matching, no score.
"""
import itertools as it
import random
import sympy as S
p=S.symbols("p0:4")
def compositions(n,k):
    if k==1:
        yield (n,)
    else:
        for a in range(n+1):
            for tail in compositions(n-a,k-1):
                yield (a,)+tail
def poly(n,rng):
    return sum(rng.randrange(-3,4)*S.prod(x**a for x,a in zip(p,ex)) for ex in compositions(n,4))
def e(x):return S.expand(x)
def dot_col(K,mu):return e(sum(p[la]*K[la][mu] for la in range(4)))
def dot_row(K,la):return e(sum(p[mu]*K[la][mu] for mu in range(4)))
def repair(A,B,n):
    assert e(sum(p[i]*(A[i]+B[i]) for i in range(4)))==0
    K0=[[S.diff(A[mu],p[la])/n for mu in range(4)] for la in range(4)]
    R=[e(-B[la]-dot_row(K0,la)) for la in range(4)]
    assert e(sum(p[i]*R[i] for i in range(4)))==0
    K1=[[(n*S.diff(R[la],p[mu])+S.diff(R[mu],p[la]))/(n*n-1) for mu in range(4)] for la in range(4)]
    assert all(dot_col(K1,mu)==0 for mu in range(4))
    assert all(dot_row(K1,la)==R[la] for la in range(4))
    return [[e(K0[la][mu]+K1[la][mu]) for mu in range(4)] for la in range(4)]
def parity(pi):return (-1)**sum(pi[i]>pi[j] for i in range(4) for j in range(i+1,4))
G=[(pi,s) for pi in it.permutations(range(4)) for s in it.product((-1,1),repeat=4) if parity(pi)*S.prod(s)==1]
assert len(G)==192
def transformed(state,pi,s):
    indices,ex=state
    sign=S.prod(s[i] for i in indices)*S.prod(s[i]**ex[i] for i in range(4))
    xx=[0]*4
    for i,a in enumerate(ex): xx[pi[i]]=a
    return (tuple(pi[i] for i in indices),tuple(xx)),int(sign)
def invariant_dim(rank,degree):
    states=set(it.product(it.product(range(4),repeat=rank),compositions(degree,4)))
    valid=0
    while states:
        v=min(states);orb={}
        inconsistent=False
        for pi,s in G:
            w,sg=transformed(v,pi,s)
            if w in orb and orb[w]!=sg: inconsistent=True
            orb[w]=sg
        states.difference_update(orb)
        if not inconsistent:valid+=1
    return valid
rng=random.Random(72941)
checks=0
for n in (2,4):
    for _ in range(12):
        K=[[poly(n-1,rng) for j in range(4)] for i in range(4)]
        A=[dot_col(K,j) for j in range(4)]
        B=[-dot_row(K,i) for i in range(4)]
        L=repair(A,B,n)
        for i in range(4):
            assert dot_col(L,i)==A[i];assert -dot_row(L,i)==B[i];checks+=2
dims={ (4,0):invariant_dim(4,0),(2,2):invariant_dim(2,2),(2,4):invariant_dim(2,4)}
print("proper signed permutations",len(G),"invariant dimensions",dims)
assert dims=={(4,0):5,(2,2):3,(2,4):8}
print("PASS",checks,"exact divergence equations plus compatibility and invariant orbit checks")
