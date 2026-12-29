#!/usr/bin/env python3
# Independent exact symbolic Stasheff check in Laurent ring Z[xi,kappa,kappa^-1].
from itertools import product
from collections import defaultdict
u,S,Y,X=range(4)
parity=(0,0,0,1);n2=(0,0,4,5);charge=(0,2,2,3)
# Output terms (basis label, xi exponent, kappa exponent, integer coefficient).
def m(k,a):
 if k==1:
  return [(Y,0,1,1)] if a==(X,) else []
 if k==2:
  if a[0]==u:return [(a[1],0,0,1)]
  if a[1]==u:return [(a[0],0,0,1)]
  if a==(S,S):return [(u,1,0,1)]
  return []
 if k==3:
  if a==(S,S,Y):return [(X,1,-1,-1)]
  if a==(Y,S,S):return [(X,1,-1,1)]
 return []
ops=0
for k in range(1,4):
 for args in product(range(4),repeat=k):
  for z,a,b,c in m(k,args):
   assert n2[z]==sum(n2[x] for x in args)+k-2
   assert (charge[z]-sum(charge[x] for x in args)-(k-2))%4==0
   assert (parity[z]-sum(parity[x] for x in args)-(2-k))%2==0
   ops+=1
checks=0
for n in range(1,6):
 for args in product(range(4),repeat=n):
  rhs=defaultdict(int)
  for s in range(1,n+1):
   for r in range(n-s+1):
    t=n-r-s
    # Standard cohomological unshifted A∞ convention, with Koszul tensor sign.
    sign=(-1)**((r+s*t+(2-s)*sum(parity[x] for x in args[:r]))%2)
    for z,a,b,c in m(s,args[r:r+s]):
     for w,d,e,f in m(r+1+t,args[:r]+(z,)+args[r+s:]):
      rhs[w,a+d,b+e]+=sign*c*f
  assert not any(rhs.values()),(n,args,dict(rhs))
  checks+=1
# n>5 has no nonzero nested operations when only m1,m2,m3 are present.
for k in (1,3):
 for args in product(range(4),repeat=k):
  if u in args: assert not m(k,args)
print('PASS symbolic strict unit, grading,',ops,'nonzero operator entries,',checks,'Stasheff identities; n>5 identically zero.')
