#!/usr/bin/env python3
"""Exact weighted tree currents and normalized antipodal cap algebra."""
from fractions import Fraction as F
from itertools import combinations, product
from collections import deque
import sympy as s

E=list(combinations(range(4),2))
C=[2,3,5,7,11,13]
z=0
mean=[0]*6
tests=0
for S in combinations(range(6),3):
    neigh=[[] for _ in range(4)]
    w=1
    for e in S:
        u,v=E[e]
        neigh[u].append((v,e,1))
        neigh[v].append((u,e,-1))
        w*=C[e]
    q=deque([(0,[])])
    seen={0}
    paths={}
    while q:
        u,path=q.popleft()
        paths[u]=path
        for v,e,sign in neigh[u]:
            if v not in seen:
                q.append((v,path+[(e,sign)]))
                seen.add(v)
    if len(seen)!=4:
        continue
    z+=w
    for e,sign in paths[3]:
        mean[e]+=sign*w
assert z==3754 and mean==[688,1011,2055,-49,737,962]
tests+=1
for u in range(4):
    assert sum((int(u==a)-int(u==b))*mean[e] for e,(a,b) in enumerate(E))==z*(int(u==0)-int(u==3))
    tests+=1
for a,b,c in combinations(range(4),3):
    terms=[(a,b,1),(b,c,1),(a,c,-1)]
    assert sum(sign*F(mean[E.index((u,v))],C[E.index((u,v))]) for u,v,sign in terms)==0
    tests+=1

# Taylor in s=u+v for Q=-exp(s e3); derivative of the quotient
# keeps the normalization and the first-response zero.
k,h=s.symbols('k h')
radial=[(F(3,5),F(4,5)),(F(12,13),F(5,13)),(F(1),F(0))]
for ws in product((1,2,5),repeat=3):
    raw=[]
    for w,(t,d) in zip(ws,radial):
        for w3 in (d,-d,0,0,0,0):
            weight=w*(1-k*w3*h+(k*t+k**2*w3**2)*h**2/2)
            raw.append((t,4*t**2-1,weight,w))
    Z=sum(r[2] for r in raw)
    A=sum(r[1]*r[2] for r in raw)
    quotient=s.series(A/Z,h,0,3).removeO().expand()
    assert quotient.coeff(h,1)==0
    ave=lambda fn: sum(F(r[3])*fn(r[0],r[1]) for r in raw)/sum(r[3] for r in raw)
    cov=ave(lambda t,o:t*o)-ave(lambda t,o:t)*ave(lambda t,o:o)
    var=ave(lambda t,o:(1-t*t)**2)-ave(lambda t,o:1-t*t)**2
    assert s.expand(2*quotient.coeff(h,2)-(k*cov-F(4,3)*k*k*var))==0
    tests+=2
print(f"PASS: {tests} exact weighted-tree and normalized cap checks")
