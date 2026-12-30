"""Exact finite stopping-witness support inequality for overflow size.

Tests combinatorial implication only, not actual marked-source rates.
"""
from fractions import Fraction as Q
from random import Random
rng=Random(79081)
for trial in range(1500):
    n=rng.randrange(2,70)
    adj=[set() for _ in range(n)]
    for v in range(n):
        for u in range(v):
            if rng.randrange(15)==0:adj[v].add(u);adj[u].add(v)
    beta=[rng.randrange(10,1000) for _ in range(n)]
    weight=[rng.randrange(1,30) for _ in range(n)]
    P=[rng.randrange(1,1000) for _ in range(n)]
    K=rng.randrange(1,9)
    unseen=set(range(n));components=[]
    while unseen:
        v=min(unseen);C={v};todo=[v];unseen.remove(v)
        while todo:
            a=todo.pop()
            for w in adj[a]&unseen:
                unseen.remove(w);C.add(w);todo.append(w)
        components.append(C)
    chosen=set();lhs=0
    for C in components:
        if sum(weight[v] for v in C)<K*min(beta[v] for v in C):continue
        lhs+=sum(P[v] for v in C)
        for v in C:
            A={v}
            while sum(weight[w] for w in A)<K*min(beta[w] for w in A):
                old=set(A)
                cand=set().union(*(adj[w] for w in A))&C-A
                assert cand
                A.add(min(cand))
                assert sum(weight[w] for w in old)<K*min(beta[w] for w in old)
            assert v in A and A<=C
            chosen.add(frozenset(A))
    rhs=sum(sum(P[v] for v in A) for A in chosen)
    assert lhs<=rhs
print("PASS 1,500 exact finite overflow stopping-witness and weighted size inequalities.")
print("No original positive Q² coefficient, actual atlas, or weighted rooted tree rate tested.")
