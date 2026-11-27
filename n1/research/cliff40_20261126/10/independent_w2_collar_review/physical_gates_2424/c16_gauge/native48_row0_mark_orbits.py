from collections import defaultdict,Counter
from itertools import product,combinations
from fractions import Fraction as Q
from hashlib import sha256
import json
from native48_pilot import R,w
from native48_polymer import nb
row=R[0]; assert len(row)==85 and set(map(abs,row.values()))=={1}
maps=list(product((0,1),range(16)))
def transform(e,swap,ref):
 x=list(e[:4]);d=e[4]
 if swap:
  x[2],x[3]=x[3],x[2]
  if d in (2,3):d=5-d
 for j in range(4):
  if ref>>j&1:x[j]=((8 if j==0 else 0)-x[j]-(j==d))%16
 return tuple(x)+(d,),1-2*((ref>>d)&1)
cache={e:[transform(e,*m) for m in maps] for e in row}
def rep(e,f):
 best=None; sg=set()
 for (a,u),(b,v) in zip(cache[e],cache[f]):
  for x,y in ((a,b),(b,a)):
   z=(x[0],x[4],y[0],y[4],*((y[i]-x[i])%16 for i in (1,2,3)))
   if best is None or z<best:best=z;sg={u*v}
   elif z==best:sg.add(u*v)
 return best,sg
H=defaultdict(int);K=Counter(); killed=0; records=[]
for e,f in combinations(sorted(row),2):
 p,ss=rep(e,f)
 if len(ss)>1:killed+=1;continue
 a=int(2*row[e]*row[f])*next(iter(ss)); H[p]+=a;K[p]+=1
 records.append((e,f,p,a))
def star(x):
 return {e:c for d in range(4) for e,c in [(x+(d,),1),(nb(x,d,-1)+(d,),-1)]}
co=dict(row); undo=[]
while True:
 V={x for e in co for x in [e[:4],nb(e[:4],e[4],1)]}
 choices=[]
 for x in V:
  v=star(x)
  for s in (-1,1):
   gain=sum(int(co.get(e,0)!=0)-int(co.get(e,0)+s*z!=0) for e,z in v.items())
   choices.append((gain,x,s))
 g,x,s=max(choices)
 if g<=0:break
 undo.append((x,s,g))
 for e,z in star(x).items():
  co[e]=co.get(e,0)+s*z
  if not co[e]:del co[e]
def curls(co):
 pla=defaultdict(int)
 for e,v in co.items():
  x,d=e[:4],e[4]
  for j in range(4):
   if j==d:continue
   lo,hi=sorted((d,j));sg=(1 if d==lo else -1)
   pla[x,lo,hi]+=sg*v
   pla[nb(x,j,-1),lo,hi]-=sg*v
 return {p:v for p,v in pla.items() if v}
C=curls(row);assert C and C==curls(co)
def cycles(rows):
 for d in range(4):
  for a in product(range(16),repeat=3):
   t=list(a);t.insert(d,0);t=tuple(t)
   yield sum(rows.get(nb(t,d,k)+(d,),0) for k in range(16))
assert list(cycles(row))==list(cycles(co))
def pin(r):
 return sha256(json.dumps(sorted((list(e),str(v)) for e,v in r.items()),separators=(',',':')).encode()).hexdigest()
supported=[(e,f,p,a) for e,f,p,a in records if H[p] and any(
 e in (x+(i,),nb(x,j,1)+(i,),x+(j,),nb(x,i,1)+(j,)) and
 f in (x+(i,),nb(x,j,1)+(i,),x+(j,),nb(x,i,1)+(j,))
 for (x,i,j) in C)]
D={rep(e,e)[0] for e in row}
U=set().union(*(set(r) for r,g in zip(R,w) if g))
assert len(D)>0 and len(U)>0
print(json.dumps(dict(diagonal_orbits=len(D),full_projected_active_rows=sum(bool(x) for x in w),full_projected_active_edge_union=len(U),gauge_support_lower_bound=(len(C)+5)//6,marks=len(row),pin=pin(row),candidate_pairs=len(row)*(len(row)-1)//2,
 symmetry_forced_zero_pairs=killed,aligned_pair_orbits=len(H),exact_canceled_orbits=sum(v==0 for v in H.values()),
 surviving_pairs=sum(K[p] for p,v in H.items() if v),surviving_orbits=sum(v!=0 for v in H.values()),
 integer_star_steps=undo,after_star_marks=len(co),after_star_pin=pin(co),nonzero_plaquette_fluxes=len(C),
 same_nonzero_flux_and_torus_periods=True,example_surviving_cross=supported[0],
 orbit_weights=[[p,H[p],K[p]] for p in sorted(H)]),indent=2))
