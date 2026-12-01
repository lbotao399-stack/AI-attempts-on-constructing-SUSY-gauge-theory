"""Side-3 exact spatial Wilson center characters and sparse A3 paths."""
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
N=3
origin=(0,0,0)
def step(x, i, s):
 return tuple((v+s)%N if j==i else v for j,v in enumerate(x))
def word(x, ds):
 es=[]
 for d in ds:
  i=abs(d)-1
  if d>0:
   es.append((x,i));x=step(x,i,1)
  else:
   x=step(x,i,-1);es.append((x,i))
 return frozenset(es)
def clover(x,i,j):
 return [word(x,ds) for ds in [(i,j,-i,-j),(j,-i,-j,i),(-i,-j,i,j),(-j,i,j,-i)]]
PS=[word(x,(i,j,-i,-j)) for x in product(range(3),repeat=3) for i,j in combinations(range(1,4),2)]
assert len(set(PS))==81 and all(len(p)==4 for p in PS)
hist={}
for p,q in combinations(PS,2):
 z=len(p^q)
 hist[z]=hist.get(z,0)+1
assert set(hist)=={6,8}
P=word(step(origin,0,1),(1,2,-1,-2))
e0=(origin,2);e1=(origin,0)
assert len(set(P)|{e0,e1})==6
hits=[]
for i,j in ((i,j) for i in range(1,4) for j in range(1,4) if i!=j):
 for d in (1,-1):
  nb=step(origin,i-1,d)
  e=(origin if d==1 else nb,i-1)
  for ix,p in enumerate(clover(nb,i,j)):
   if p==P:hits.append((i,j,d,e,ix))
assert len(hits)==2 and sum(x[3]==e1 for x in hits)==1
print('81 actual spatial plaquette characters; symmetric-difference size histogram:',hist)
print('Selected six-link pattern; A3 matching plaquette terms (i,j,dir,transport,clover slot):',hits)
def poch(x,n):return prod(x+j for j in range(n))
def haar(degrees):
 if any(d%2 for d in degrees):return F(0)
 ns=[d//2 for d in degrees]
 return prod(poch(F(1,2),n) for n in ns)/poch(F(2),sum(ns))
assert haar((2,0,0,0))==F(1,4)
assert haar((4,0,0,0))==F(1,8)
assert haar((2,2,0,0))==F(1,24)
assert haar((1,1,0,0))==0
assert sum(haar(tuple(4 if i==j else 0 for i in range(4))) for j in range(4))+2*sum(haar(tuple(2 if i in (j,k) else 0 for i in range(4))) for j,k in combinations(range(4),2))==1
print('Exact quaternion Haar contraction controls:',F(1,4),F(1,8),F(1,24))
