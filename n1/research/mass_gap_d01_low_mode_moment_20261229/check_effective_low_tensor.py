#!/usr/bin/env python3
"""Exact finite checks of low tensor F_h identity and rank attenuation; no physical occurrence claim."""
from fractions import Fraction as F
from itertools import combinations
from math import comb,prod
from random import Random
rng=Random(20261229)
checks=0
for n in range(12):
 for rep in range(10):
    m=F(1,rng.randint(2,8));t=[F(rng.randint(0,8),100) * m for _ in range(n)]
    c=[2*x/(1+x*x) for x in t];s=[(1-x*x)/(1+x*x) for x in t]
    d2=[x*x+m*m*y*y for x,y in zip(c,s)];p2=prod(d2)
    assert all(0<=x<=m and x*x+y*y==1 for x,y in zip(c,s))
    assert all(z<=(x+m*y)**2 for x,y,z in zip(c,s,d2));checks+=1
    for h in range(0,min(5,n)+1):
      total=F(0);raw=F(0)
      for S in combinations(range(n),h):
        S=set(S)
        total+=prod((s[j]**2 if j in S else c[j]**2)/d2[j] for j in range(n))
        raw+=prod(s[j]**2 if j in S else c[j]**2 for j in range(n))
      F2=m**(2*h)*total
      assert F2*p2==m**(2*h)*raw
      assert 0<=F2<=comb(n,h)*F(4,7)**(n-h)
      if h==0: assert F2*p2==prod(x*x for x in c)
      checks+=1
print('PASS',checks,'exact F_h identity, hybrid-factor and rank bound checks')
