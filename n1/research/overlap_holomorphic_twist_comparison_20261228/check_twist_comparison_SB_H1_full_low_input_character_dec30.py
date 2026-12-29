"""Exact full free invariant multiplicity for the N6 SB primitive target.
Original Ring jets: λ(d+1,d), barλ(d,d+1), F(d+2,d), barF(d,d+2).
Left/right weights doubled, gauge adjoint weights integers; physical Z4 charge +1.
Counts all invariant raw free EOM jets, not just relative subalgebra.
"""
from collections import Counter
from itertools import combinations_with_replacement, combinations
from functools import lru_cache
types=[]
for name,w0,l0,r0,ch,odd in [('lam',3,1,0,1,1),('barlam',3,0,1,-1,1),('F',4,2,0,0,0),('barF',4,0,2,0,0)]:
 for d in range((13-w0)//2+1):
  types.append((name,d,w0+2*d,l0+d,r0+d,ch,odd))
@lru_cache(None)
def char(t,k):
 _,_,_,l,r,_,odd=t
 basis=[(a,b,c) for a in range(-l,l+1,2) for b in range(-r,r+1,2) for c in (-1,0,1)]
 cc=Counter()
 for group in (combinations(basis,k) if odd else combinations_with_replacement(basis,k)):
  cc[tuple(sum(x[i] for x in group) for i in range(3))]+=1
 return cc
def mul(a,b):
 c=Counter()
 for (x,y,z),v in a.items():
  for (u,w,s),p in b.items():c[x+u,y+w,z+s]+=v*p
 return c
def run(weight_max,right,charge):
 ans=[]
 for k in range(1,5):
  for idx in combinations_with_replacement(range(len(types)),k):
   ts=[types[i] for i in idx];weight=sum(t[2] for t in ts)
   if weight>weight_max or sum(t[5] for t in ts)%4!=charge:continue
   if sum(t[4] for t in ts)<right or sum(t[3] for t in ts)%2:continue
   if (sum(t[4] for t in ts)-right)%2:continue
   c=Counter({(0,0,0):1})
   for i,m in Counter(idx).items():c=mul(c,char(types[i],m))
   n=c[0,right,0]-c[2,right,0]-c[0,right,1]+c[2,right,1]
   assert n>=0
   if n:ans.append((weight,k,tuple((t[0],t[1])for t in ts),n))
 print('w2,right2,charge',weight_max,right,charge,'roster',ans)
 return ans
assert run(6,0,2)==[(6,2,(('lam',0),('lam',0)),1),(6,2,(('barlam',0),('barlam',0)),1)]
assert run(8,4,0)==[(8,2,(('barF',0),('barF',0)),1)]
print('PASS full low physical S/B input sectors exclusively two-field; no odd count or lower nonidentity direction')
