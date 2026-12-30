#!/usr/bin/env python3
"""Exact Gaussian-integer draft raw reflection permutations on admitted odd
canonical w7/2, w9/2 and mixed lower profiles; parity twist cancels only
when used at both numerical matrix endpoints. No OS / selected matrices."""
import runpy,sys
from pathlib import Path
from itertools import combinations,combinations_with_replacement,product
base=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name("U04-actual-contact-reflection-exact-GaussianInt-regression.py")
p=runpy.run_path(str(base));C=p["C"];gammas=p["gammas"];mul=p["mul"];neg=p["neg"];total=p["total"];Z=p["Z"];O=p["O"]
V=range(4);P=list(combinations(V,2))
df=[(d,a,b) for d in V for a,b in P if not d<a];assert len(df)==20
W7=[("F_l",P0,a) for P0,a in product(P,V)]
W9=[("F_Dl",P0,d,a) for P0,d,a in product(P,V,V)]+[("DF_l",x,a) for x,a in product(df,V)]+[("lll",a) for a in combinations_with_replacement(V,3)]
lower=[("lower",x,γ) for x in W7 for γ in [(),(0,),(1,),(2,),(3,)]]
assert len(W7)==24 and len(W9)==196 and len(lower)==120
count=0
for mu,g in enumerate(gammas):
 T=[[total(mul(C[a][c],g[c][b]) for c in V)for b in V]for a in V]
 spin=[next((j,x) for j,x in enumerate(row) if x!=Z)for row in T]
 def sg(ds):return (-1 if sum(d==mu for d in ds)%2 else 1,0)
 def refl(x):
  k,*q=x
  if k in ("F_l","DF_l"):
   a,b=q;j,z=spin[b];return (k,a,j),mul(sg(a),z)
  if k=="F_Dl":
   a,d,b=q;j,z=spin[b];return (k,a,d,j),mul(sg(a+(d,)),z)
  if k=="lll":
   a=q[0];target=tuple(sorted(spin[b][0] for b in a));coef=neg(mul(mul(spin[a[0]][1],spin[a[1]][1]),spin[a[2]][1]))
   return (k,target),coef
  if k=="lower":
   a,γ=q;b,c=refl(a);return(k,b,γ),mul(c,sg(γ))
  raise ValueError(x)
 for B in (W7,W9,lower):
  image=set()
  for x in B:
   y,c=refl(x);assert y in B and c!=Z;image.add(y)
   z,b=refl(y);assert z==x and mul(p["conj"](c),b)==O
   # same odd twist at both ends retains the involution
   assert mul(p["conj"](neg(c)),neg(b))==O
   count+=3
  assert len(image)==len(B);count+=1
print("PASS",count,"exact odd canonical reflection coordinate, involution and parity-twist checks")
