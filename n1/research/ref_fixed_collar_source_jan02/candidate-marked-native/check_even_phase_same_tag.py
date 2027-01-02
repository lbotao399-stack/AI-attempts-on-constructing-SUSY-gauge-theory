#!/usr/bin/env python3
"""Independent exact signed phase and same-tag coefficient checks.
This is not a Lean replay and not an integrated owner/transfer check.
"""
from itertools import combinations, product
from fractions import Fraction as F

# Native phase in doubled-tag order: true -> i, false -> -i.
# Use integer exponents modulo four, avoiding floating point.
tags = [(b,j) for b in (False,True) for j in range(6)]
for mask in range(1<<len(tags)):
    K=[tags[j] for j in range(len(tags)) if mask>>j&1]
    signed=sum(1 if b else -1 for b,_ in K)
    exponent=signed%4
    if len(K)%2==0:
        assert exponent in (0,2)
        w=1 if exponent==0 else -1
        for z in (F(-3,7),F(0),F(5,11)):
            p=(1+w)*z/2
            q=(1-w)*z/2
            assert p+q==z and abs(p)+abs(q)==abs(z)
assert sum(1 if b else -1 for b in (True,False))%4==0
assert sum(1 if b else -1 for b in (True,True))%4==2
assert sum(1 if b else -1 for b in (False,False))%4==2

def ordered_pair(p,q):
    if p==q:
        return None, F(0)
    return tuple(sorted((p,q))),F(1 if p<q else -1)

def quad(K,b):
    N=len(K); A={}
    for i,j in product(range(N),repeat=2):
        S,sign=ordered_pair((b,i),(b,j))
        if sign:
            A[S]=A.get(S,F(0))+F(K[i][j])*sign/2
    return A

def read(A,i,j):
    S,sign=ordered_pair(i,j)
    return sign*A.get(S,F(0))

count=0
for N in range(1,8):
    # All exact matrix units, including diagonal collision, and both tags.
    for k,l in product(range(N),repeat=2):
        K=[[F(int((i,j)==(k,l)),3) for j in range(N)] for i in range(N)]
        for b in (False,True):
            A=quad(K,b)
            for i,j in product(range(N),repeat=2):
                assert read(A,(b,i),(b,j))==(K[i][j]-K[j][i])/2
                assert read(A,(not b,i),(b,j))==0
                count+=1
    # Every unordered distinct pair appears in exactly two orders.
    for p,q in combinations(range(N),2):
        S,_=ordered_pair(p,q)
        assert sum(ordered_pair(i,j)[0]==S for i,j in product(range(N),repeat=2))==2
print("PASS: 4096 phase masks; %d exact same-tag matrix-unit row tests; collision/ordering incidence verified" % count)
