"""Exact combinatorial/summation diagnostics; not a native or physical certificate."""
from fractions import Fraction as F
from math import comb
from random import Random
r=Random(20270102)
for i in range(1000):
    path=[(r.randrange(4), r.choice((-1,1))) for _ in range(r.randrange(24))]
    D=len(path)
    lift=tuple(sum(s for a,s in path if a==j) for j in range(4))
    inv=sum(a[0]>b[0] for i,a in enumerate(path) for b in path[i+1:])
    swaps=0
    while True:
        j=next((j for j in range(len(path)-1) if path[j][0]>path[j+1][0]),None)
        if j is None: break
        path[j],path[j+1]=path[j+1],path[j]
        swaps+=1
    assert swaps==inv<=D*(D-1)//2
    stack=[]
    for a,s in path:
        if stack and stack[-1]==(a,-s): stack.pop()
        else: stack.append((a,s))
    assert stack==[(a,(1 if n>0 else -1)) for a,n in enumerate(lift) for _ in range(abs(n))]
for q0 in range(1,20):
    q=F(q0,20); d=F(1,1000); t=F(5,3)
    v=sum(F(comb(2*n,n),4**n)*t*d*q**(n-1) for n in range(1,40))
    assert v<=t*d/(1-q)
print('PASS 1000 signed lifted sorting cases; 19 exact rational marked binomial sums')
