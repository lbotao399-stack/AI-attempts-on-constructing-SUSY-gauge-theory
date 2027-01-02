"""Exact finite support factoring, numbered-copy and whole raw polynomial diagnostics."""
from random import Random
from fractions import Fraction as Q
from math import factorial
from itertools import product
rng=Random(301)
def components(sets,edges=()):
    n=len(sets);A=[set() for i in range(n)]
    for i in range(n):
        for j in range(i):
            if sets[i]&sets[j]:A[i].add(j);A[j].add(i)
    for i,j in edges:A[i].add(j);A[j].add(i)
    out={};seen=set()
    for i in range(n):
        if i in seen:continue
        todo=[i];S={i}
        while todo:
            j=todo.pop()
            for k in A[j]-S:S.add(k);todo.append(k)
        seen|=S
        for j in S:out[j]=frozenset(S)
    return out
for _ in range(150):
    n=rng.randrange(1,7);m=rng.randrange(1,5)
    X=[set(rng.sample(range(12),rng.randrange(1,4))) for i in range(n)]
    R=[set(rng.sample(range(12),rng.randrange(1,6))) for i in range(m)]
    inc=[set(j for j in range(m) if rng.randrange(3)==0) for i in range(n)]
    D=set(rng.sample(range(12),rng.randrange(1,4)))
    full=[D]+[X[i]|set.union(set(),*(R[j] for j in inc[i])) for i in range(n)]+R
    local=[D]+X+R
    edges=[(1+i,1+n+j) for i in range(n) for j in inc[i]]
    c1=components(full);c2=components(local,edges)
    assert c1==c2
    for i in range(len(full)):
        S=c1[i]
        assert set.union(set(),*(full[j] for j in S))==set.union(set(),*(local[j] for j in S))
for _ in range(90):
    n=rng.randrange(1,5);B=[Q(rng.randrange(1,8),20) for j in range(n)]
    cap=rng.randrange(1,5)
    lhs=sum((__import__('functools').reduce(lambda a,b:a*b,(B[j]**k[j]/factorial(k[j]) for j in range(n)),Q(1))) for k in product(range(cap+1),repeat=n))
    rhs=__import__('functools').reduce(lambda a,b:a*b,(sum(v**k/factorial(k) for k in range(cap+1)) for v in B),Q(1))
    assert lhs==rhs
print('PASS 150 exact owner-incidence/source graph connectivity+union and 90 numbered-copy factorial checks')
