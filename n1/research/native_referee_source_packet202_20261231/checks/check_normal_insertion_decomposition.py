#!/usr/bin/env python3
"""Exact mixed normal-slot insertion decomposition, including action order.

Arbitrary same-half covariance (may be non-positive), cross and
insertion-side pairings from finite positive real mode Gram.
No same-slot insertion contraction. Full recursion vs partition into
creators and annihilators, exact odd crossings, sequential removals,
and residual open permutation Gram (all fractions exact).
"""
from fractions import Fraction as F
from itertools import permutations,product
from random import Random
rng=Random(23131)

def wick(L,C):
 if not L:return F(1)
 a,*tail=L; z=F(0)
 for j,b in enumerate(tail):
  if a[1]!=b[1]:continue
  sg=(-1)**sum(v[1] for v in tail[:j]) if a[1] else 1
  z+=sg*C[a[0],b[0]]*wick(tail[:j]+tail[j+1:],C)
 return z

def partial(L,C):
 if not L:return [(F(1),())]
 a,*tail=L
 z=[(c,(a,)+o) for c,o in partial(tail,C)]
 for j,b in enumerate(tail):
  if a[1]!=b[1]:continue
  sg=(-1)**sum(v[1] for v in tail[:j]) if a[1] else 1
  z.extend((sg*C[a[0],b[0]]*c,o) for c,o in partial(tail[:j]+tail[j+1:],C))
 return z

def perm_sign(perm):return (-1)**sum(a>b for i,a in enumerate(perm) for b in perm[i+1:])
def cross(L,R,dot):
 out=F(1)
 for odd in (False,True):
  l=[a for a,o in L if o==odd];r=[a for a,o in R if o==odd]
  if len(l)!=len(r):return F(0)
  z=F(0)
  for perm in permutations(range(len(l))):
   c=F(perm_sign(perm) if odd else 1)
   for i,j in enumerate(perm):c*=dot(l[i],r[j])
   z+=c
  out*=z
 return out

def remove(L,u,dot):
 out=[]
 for j,a in enumerate(L):
  if a[1]!=u[1]:continue
  sg=(-1)**sum(v[1] for v in L[:j]) if u[1] else 1
  out.append((sg*dot(a[0],u[0]),L[:j]+L[j+1:]))
 return out

def chain(L,U,dot):
 z=[(F(1),L)]
 for u in U:z=[(c*d,p) for c,o in z for d,p in remove(o,u,dot)]
 return z

def run(n,m,k):
 l=[(('l',i),bool(rng.randrange(2))) for i in range(n)]
 r=[(('r',i),bool(rng.randrange(2))) for i in range(m)]
 v=[(('v',i),bool(rng.randrange(2))) for i in range(k)]
 modes={a:[F(rng.randrange(-3,4),rng.randrange(1,4)) for _ in range(3)] for a,_ in l+r+v}
 def dot(a,b):return sum(x*y for x,y in zip(modes[a],modes[b]))
 C={};lr={}
 for half in (l,r):
  for i,(a,o) in enumerate(half):
   for b,o2 in half[i+1:]:
    C[a,b]=F(rng.randrange(-4,5),rng.randrange(1,5)) if o==o2 and rng.randrange(3) else F(0)
 for i,(a,_) in enumerate(l):
  for b,_ in l[i+1:]:lr[b,a]=C[a,b]
 for i,(a,_) in enumerate(r):
  for b,_ in r[i+1:]:lr[a,b]=C[a,b]
 for a,o in l:
  for b,o2 in v+r:lr[a,b]=dot(a,b) if o==o2 else F(0)
 for a,o in v:
  for b,o2 in r:lr[a,b]=dot(a,b) if o==o2 else F(0)
 for i,(a,_) in enumerate(v):
  for b,_ in v[i+1:]:lr[a,b]=F(0)
 full=wick(list(reversed(l))+v+r,lr)
 out=F(0)
 for s in product([False,True],repeat=k):
  creators=[a for a,x in zip(v,s) if x]
  annih=list(reversed([a for a,x in zip(v,s) if not x]))
  sg=(-1)**sum(not s[i] and s[j] and v[i][1] and v[j][1] for i in range(k) for j in range(i+1,k))
  out+=sg*sum(c*d*e*f*cross(p,q,dot)
    for c,o in partial(l,C) for d,w in partial(r,C)
    for e,p in chain(o,creators,dot) for f,q in chain(w,annih,dot))
 assert out==full,(n,m,k,l,r,v,out,full)

count=0
for n in range(6):
 for m in range(6):
  for k in range(5):
   for _ in range(8):run(n,m,k);count+=1
print(f"PASS {count} exact ordered mixed normal-slot insertions, arbitrary internal half covariance, creator normal sign and reverse annihilator action order.")
