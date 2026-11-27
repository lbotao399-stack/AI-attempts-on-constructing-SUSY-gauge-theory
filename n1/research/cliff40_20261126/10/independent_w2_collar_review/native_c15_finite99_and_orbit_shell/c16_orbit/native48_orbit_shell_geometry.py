from native48_pilot import R
from native48_polymer import neighbors,edge
from native48_nonflat import qsign
from collections import Counter
from pathlib import Path
from hashlib import sha256
from itertools import product
import json
N=16
A={((4+i)%N,(6-i)%N,j,3) for i in range(N) for j in (5,7)}
O={x for q in A for x in neighbors(q)}
B={x for y in O for x in neighbors(y)}-A
V={x for y in B for x in neighbors(y)}-O
C1={x for y in V for x in neighbors(y)}-A-B
W={x for y in C1 for x in neighbors(y)}
C2={x for y in W for x in neighbors(y)}-A-B-C1
assert V<=W and (len(B),len(V),len(C1),len(W),len(C2))==(480,928,1504,3136,3040)
row=R[0]
def marks(o,y):
 e,d=edge(o,y)
 return int(d*row.get(e,0))
def signs(o,y):
 e,d=edge(o,y)
 return qsign(e[:4],e[4],0,1)
def group(o):return "O" if o in O else "V" if o in V else "Wfar" if o in W else "later"
Z={(3,5,5,5),(4,5,4,5)}
assert Z<=C1
T={x for y in Z for x in neighbors(y)}
assert len(T)==14 and T<=W
n=sorted(Z)
shared=[o for o in T if len(Z&set(neighbors(o)))==2]
assert len(shared)==2 and len(set(shared)&V)==1
sides={}
with open('native48_orbit_shell_pair_input.txt','w') as f:
 print(len(T),file=f)
 for o in sorted(T):
  which=0 if o in V else 1
  rec=[(n.index(y) if y in Z else 2,signs(o,y),marks(o,y)) for y in sorted(neighbors(o))]
  sides[o]=rec
  print(which,*(z for t in rec for z in t),file=f)
strength=Counter();touch=Counter();rest=Counter();rest_score=Counter()
outside=[p for p in product(range(N),repeat=4) if sum(p)%2 and p not in O]
for o in outside:
 field=field_s=field_ss=0
 for y in neighbors(o):
  σ=signs(o,y);κ=marks(o,y)
  if κ:strength[group(o)]+=1
  field+=σ;field_s+=σ*κ;field_ss-=σ*κ*κ
 gg=field*field;ggss=2*(field_s*field_s+field*field_ss)
 if o not in T:rest[gg]+=1;rest_score[gg]+=ggss
 else:
  for y in neighbors(o):
   if marks(o,y):
    touch['pair_'+group(o)]+=1
    if y in Z:touch['free_'+str(n.index(y))+'_'+group(o)]+=1
assert sum(strength.values())==79
print(json.dumps(dict(counts=dict(B=len(B),V=len(V),C1=len(C1),all_odd_incident_C1=len(W),additional_odd_not_touching_B=len(W-V),next_even_ring_neighbors=len(C2)),
 exterior_mark_split=strength,selected_pair_marks=touch,actual_pair_sites=n,
 pair_odd_fields=[dict(o=o,group=group(o),spokes=sorted(neighbors(o)),raw_sign_phase=sides[o]) for o in sorted(T)],
 shared_pair_fields=[dict(o=o,group=group(o)) for o in sorted(shared)],
 rest_star_normalizer_counts=rest,rest_mark_gss_by_squared_field=rest_score,
 source_sha={a:sha256(Path(a).read_bytes()).hexdigest() for a in ['native48_pilot.py','native48_polymer.py','native48_nonflat.py','Patch.lean']}),indent=2))
