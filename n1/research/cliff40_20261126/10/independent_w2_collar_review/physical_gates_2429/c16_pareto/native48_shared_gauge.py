from collections import defaultdict,Counter
from itertools import product
from fractions import Fraction as Q
from hashlib import sha256
import json
from native48_pilot import R,w
from native48_polymer import nb
ids=[i for i,g in enumerate(w) if g];assert len(ids)==20
Z=(0,)*len(ids)
M0={e:tuple(int(R[j].get(e,0)) for j in ids) for e in set().union(*(set(R[j]) for j in ids))}
assert len(M0)==324
add=lambda v,u,s=1:tuple(a+s*b for a,b in zip(v,u))
def star(x):
 return {e:c for d in range(4) for e,c in [(x+(d,),1),(nb(x,d,-1)+(d,),-1)]}
def vols(M):
 P=defaultdict(lambda:Z)
 for e,v in M.items():
  x,d=e[:4],e[4]
  for j in range(4):
   if j==d:continue
   u,z=sorted([d,j]);s=1 if d==u else -1
   for t,sg in ((x,s),(nb(x,j,-1),-s)):P[t,u,z]=add(P[t,u,z],v,sg)
 return {e:v for e,v in P.items() if v!=Z}
M=M0.copy();ph={};actions=[]
def options(M,x):
 S=star(x); n=sum(e in M for e in S)
 # Every gainful change must cancel at least one current nonzero vector.
 C={add(Z,M[e],-s) for e,s in S.items() if e in M}
 return [(n-sum(add(M.get(e,Z),v,s)!=Z for e,s in S.items()),x,v) for v in C]
V={x for e in M for x in [e[:4],nb(e[:4],e[4],1)]}
best=max(g for x in V for g,_,_ in options(M,x))
hist=Counter(g for x in V for g,_,_ in options(M,x))
while True:
 V={x for e in M for x in [e[:4],nb(e[:4],e[4],1)]}
 gain,x,v=max(z for x in V for z in options(M,x))
 if gain<=0:break
 actions.append((x,v,gain));ph[x]=add(ph.get(x,Z),v)
 for e,s in star(x).items():
  u=add(M.get(e,Z),v,s)
  if u==Z:M.pop(e,None)
  else:M[e]=u
C=vols(M0);assert vols(M)==C
degree=Counter(p for e in M for p in (e[:4],nb(e[:4],e[4],1)))
summary=dict(initial_union=len(M0),final_union=len(M),single_site_vector_gradient_max=best,
             site_move_gain_histogram=hist,site_moves=actions,nonzero_flux_plaquettes=len(C),
             curl_lower_bound=(len(C)+5)//6,mark_degree_max=max(degree.values()),mark_degree_histogram=Counter(degree.values()))
if __name__=='__main__': print(json.dumps(summary,indent=2))
