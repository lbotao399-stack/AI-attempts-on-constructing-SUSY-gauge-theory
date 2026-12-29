#!/usr/bin/env python3
"""Exact torus weight multiplicities; no invariant solver."""
from collections import defaultdict
from itertools import product
import sys
N=int(sys.argv[1]) if len(sys.argv)>1 else 10
D={(0,0,0,0):1}
for odd in (False,True):
 for d in range(int(odd),N+1):
  for a in range(d+1):
   w=2*a-d
   for c in (-1,0,1):
    q=defaultdict(int)
    weight=d+2*(not odd)
    if not weight:raise AssertionError
    for (n,r,m,g),v in D.items():
     for k in range(min(1 if odd else N,(N-n)//weight)+1):
      q[n+k*weight,r+k*int(odd),m+k*w,g+k*c]+=v
    D=q
def mult(n,r,w):
 return D.get((n,r,w,0),0)-D.get((n,r,w,1),0)-D.get((n,r,w+2,0),0)+D.get((n,r,w+2,1),0)
for n in range(2,N+1):
 for w in range(n%2,n+1,2):
  m=[mult(n,r,w) for r in range(n+1)]
  assert min(m)>=0
  if sum(m):print(n,w,m)
