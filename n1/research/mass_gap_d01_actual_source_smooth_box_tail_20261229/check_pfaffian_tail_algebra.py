#!/usr/bin/env python3
"""Exact finite expansion/contact checks for the smooth-box tail. No source-law simulation."""
from fractions import Fraction as F
from itertools import combinations
from functools import lru_cache
from random import Random


def pf(M, ids):
    @lru_cache(None)
    def rec(I):
        if not I: return F(1)
        return sum((-1)**(j+1)*M[I[0]][I[j]]*rec(I[1:j]+I[j+1:]) for j in range(1,len(I)))
    return rec(tuple(ids))


def random_skew(n, rng, denom=1):
    M=[[F(0) for _ in range(n)] for _ in range(n)]
    for i,j in combinations(range(n),2): M[i][j]=F(rng.randint(-7,7),denom);M[j][i]=-M[i][j]
    return M


def mul(A,B):
    C={}
    for a,x in A.items():
        for b,y in B.items():
            if a&b: continue
            inv=sum((b&((1<<i)-1)).bit_count() for i in range(a.bit_length()) if a>>i&1)
            C[a|b]=C.get(a|b,F(0))+(-1)**inv*x*y
    return {m:c for m,c in C.items() if c}


def contact(n,sign):
    Q={0:F(1)}
    for i in range(0,n,2):Q=mul(Q,{0:F(1),3<<i:F(sign)})
    return Q


def audit():
    rng=Random(421)
    checks=0
    for n in (2,4,6,8,10):
        for _ in range(12):
            M=random_skew(n,rng);D=random_skew(n,rng,41);U=[[M[i][j]+D[i][j] for j in range(n)] for i in range(n)]
            for deleted in ((),tuple(range(2)),tuple(range(min(4,n)))):
                ids=tuple(i for i in range(n) if i not in deleted)
                total=F(0)
                for k in range(0,len(ids)+1,2):
                    for Q in combinations(range(len(ids)),k):
                        qset=set(Q);J=tuple(ids[j] for j in Q);K=tuple(x for i,x in enumerate(ids) if i not in qset)
                        inv=sum(Q)-k*(k-1)//2
                        total+=(-1)**inv*pf(D,J)*pf(M,K)
                assert total==pf(U,ids);checks+=1
            raw={sum(1<<j for j in J):pf(M,tuple(i for i in range(n) if i not in J)) for k in range(0,n+1,2) for J in combinations(range(n),k)}
            raw={j:x for j,x in raw.items() if x}
            centered=mul(contact(n,-1),raw)
            assert mul(contact(n,1),centered)==raw; checks+=1
    print('PASS',checks,'exact Pfaffian subset and inverse-contact checks')

if __name__=='__main__':audit()
