#!/usr/bin/env python3
"""Exact fixed-complete-pair square check using real rational quaternion blocks.
No claim about a physical fitted trajectory: tests the determinant coefficient identity.
"""
from itertools import product
from random import Random
from fractions import Fraction

def det(M):
    M = [list(map(Fraction, r)) for r in M]
    n, ans = len(M), Fraction(1)
    for i in range(n):
        p = next((j for j in range(i,n) if M[j][i]),None)
        if p is None: return Fraction(0)
        if p != i: M[i],M[p]=M[p],M[i]; ans=-ans
        q=M[i][i]; ans*=q
        for j in range(i+1,n):
            c=M[j][i]/q
            for k in range(i+1,n): M[j][k]-=c*M[i][k]
    return ans

def matrix(n,m,rng):
    W=[[0]*(2*m) for _ in range(2*n)]
    for i in range(n):
        for j in range(m):
            a,b = rng.randint(-3,3),rng.randint(-3,3)
            W[2*i][2*j],W[2*i][2*j+1]=a,b
            W[2*i+1][2*j],W[2*i+1][2*j+1]=-b,a
    return W

def test(W,m,n,ref,B,I):
    def minor(rows):
        if len(rows)!=2*m: return Fraction(0)
        return det([W[r] for r in sorted(rows)])
    def P(C):
        S=ref^C
        v=minor([j for i in S for j in (2*i,2*i+1)])
        assert v>=0
        return v
    base=ref^B
    rows=[j for i in base-set(I) for j in (2*i,2*i+1)]
    lhs=sum(minor(rows+[2*i+k for i,k in zip(I,eps)])**2
            for eps in product((0,1),repeat=len(I)))
    rhs=0
    for bits in product((0,1),repeat=len(I)):
        A={i for i,k in zip(I,bits) if k}
        rhs+=P(B|A)*P(B|(set(I)-A))
    assert lhs==rhs,(n,m,ref,B,I,lhs,rhs)
    return lhs>0

if __name__=='__main__':
    rng=Random(20270102); trials=nonzero=0
    for n in range(1,7):
        for rep in range(12):
            m=rng.randrange(n+1); W=matrix(n,m,rng)
            ref=set(rng.sample(range(n),rng.randrange(n+1)))
            for labels in product((0,1,2),repeat=n):
                # 0 untested, 1 fixed complete pair, 2 singleton
                if rep and rng.random()>0.06: continue
                B={i for i,t in enumerate(labels) if t==1}
                I=[i for i,t in enumerate(labels) if t==2]
                if not B or not I: continue
                trials+=1; nonzero+=test(W,m,n,ref,B,I)
    print(f'PASS: {trials} exact fixed-complete-pair cases; {nonzero} nonzero (including singular/zero cases)')
