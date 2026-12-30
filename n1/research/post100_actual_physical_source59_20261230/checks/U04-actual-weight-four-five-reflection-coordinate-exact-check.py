#!/usr/bin/env python3
"""Exact even w4/w5 canonical reflected type permutations and contacts.
Native Gaussian-integer spin matrices from accepted contact fixture; contact
rows scaled by 2 for integer arithmetic. No selected numerical M or gauge law."""
import runpy,sys
from itertools import combinations,combinations_with_replacement,product
from pathlib import Path
base=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name("U04-actual-contact-reflection-exact-GaussianInt-regression.py")
p=runpy.run_path(str(base));C=p["C"];gammas=p["gammas"];mul=p["mul"];neg=p["neg"];total=p["total"];Z=p["Z"];O=p["O"]
V=range(4); P=list(combinations(V,2)); spr=list(combinations_with_replacement(V,2))
df=[(d,a,b) for d in V for a,b in P if not d<a]
# 20 retained coordinates (d<a is precisely four omitted distinct triples).
assert len(df)==20
slots=list(product(V,V)) # spin,direction
w4=[("FF",x,y) for i,x in enumerate(P) for y in P[i:]]+[("lDl",a,b,d) for a,b,d in product(V,V,V)]
w5=[("FDF",x,y) for x,y in product(P,df)]+[("lDDl",a,b,d) for a,b,d in product(V,V,spr)]+[("DlDl",i,j) for i,j in combinations(slots,2)]+[("Fll",x,a,b) for x,(a,b) in product(P,spr)]
assert len(w4)==85 and len(w5)==460
count=0
for mu,g in enumerate(gammas):
  T=[[total(mul(C[a][c],g[c][b]) for c in V)for b in V]for a in V]
  spin=[next((j,x) for j,x in enumerate(row) if x!=Z) for row in T]
  assert all(sum(x!=Z for x in row)==1 for row in T)
  def sg(ds):return (-1 if sum(d==mu for d in ds)%2 else 1,0)
  def S(a,b):return mul(spin[a][1],spin[b][1])
  def pp(a):return spin[a][0]
  def reflect(x):
    typ,*q=x
    if typ=="FF":
      a,b=q;return x,sg(a+b)
    if typ=="lDl":
      a,b,d=q;return (typ,pp(a),pp(b),d),neg(mul(sg([d]),S(a,b)))
    if typ=="FDF":
      a,b=q;return x,sg(a+b)
    if typ=="lDDl":
      a,b,d=q;return (typ,pp(a),pp(b),d),neg(mul(sg(d),S(a,b)))
    if typ=="DlDl":
      (a,d),(b,e)=q
      u=(pp(b),e);v=(pp(a),d)
      c=mul(sg([d,e]),S(a,b))
      return ((typ,u,v),c) if u<v else ((typ,v,u),neg(c))
    if typ=="Fll":
      x,a,b=q;u,v=sorted([pp(a),pp(b)])
      return (typ,x,u,v),neg(mul(sg(x),S(a,b)))
    raise ValueError(x)
  # Contact rows multiplied by two: weight4 zero; w5 lDDl=-3J,
  # DlDl=+3J same direction; others zero.
  def contact(x):
    typ,*q=x
    if typ=="lDDl":
      a,b,(d,e)=q
      return mul((3,0),C[a][b]) if d==e else Z
    if typ=="DlDl":
      (a,d),(b,e)=q
      return mul((-3,0),C[a][b]) if d==e else Z
    return Z
  for B in (w4,w5):
    image=set()
    for x in B:
      y,c=reflect(x); assert y in B and c!=Z
      image.add(y)
      z,b=reflect(y)
      assert z==x and mul(p["conj"](c),b)==O
      assert mul(c,contact(y))==p["conj"](contact(x))
      count+=3
    assert len(image)==len(B);count+=1
  for a,b,c in combinations(V,3):
    assert sg((a,b,c))==sg((b,a,c))==sg((c,a,b));count+=1
print("PASS",count,"exact w4/w5 reflected coordinate, involution and contact checks")
