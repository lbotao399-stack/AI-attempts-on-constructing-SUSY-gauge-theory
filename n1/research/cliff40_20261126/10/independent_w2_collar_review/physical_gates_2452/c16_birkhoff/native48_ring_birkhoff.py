from fractions import Fraction as Q
from math import factorial
from pathlib import Path
from collections import defaultdict
from native48_polymer import edge,neighbors
from native48_nonflat import qsign
from native48_rational_gram_api import times,div
import json
p=json.loads(Path(__file__).with_name('native48_ring_feedback.json').read_text())
a=tuple(p['actual_path'][1])
R=[((a[0]+n)%16,(a[1]-n)%16,*a[2:]) for n in range(16)]
S=set(R)
O={o for v in R for o in neighbors(v)}
edges=lambda x,y:edge(x,y)[0]
def sg(x,y):
 e=edges(x,y);return qsign(e[:4],e[4],0,1)
sites=defaultdict(list)
for o in O:
 for t in set(neighbors(o))-S:
  sites[t].append(o)
q=R[8];found=[]
for z,os in sites.items():
 if len(os)!=1:continue
 o=os[0]
 if set(neighbors(o))&S!={q}:continue
 hs=sum(sg(o,z0) for z0 in set(neighbors(o))-{z,q})
 if hs==6 and sg(o,z)==sg(o,q)==1:found.append((z,o))
assert found
z,o=min(found)
def F(r,N=24):
 t=Q(r*r,4)
 k=sum(t**j/(factorial(j)*factorial(j+1)) for j in range(N+1))
 return k,k+t**(N+1)/(factorial(N+1)*factorial(N+2))/(1-t/((N+2)*(N+3)))
d=div(times(F(8),F(4)),times(F(6),F(6)))
assert d[0]>1
e=sum(Q(1,factorial(j)) for j in range(25))+Q(2,factorial(25))
gamma=(e-1)/(e+1)
# Distances to edge endpoints from each side of the ring.
diam=2*(gamma**6+gamma**7)
# tanh(t) <= t and tanh(1/4)<1/4.
tv_pair=diam/16
psi=8*tv_pair
assert psi<Q(1,50)
print(json.dumps(dict(ring_label=p['ring_id'],plaquette_indices=[0,1],unary_index=8,
 changed_external=z,odd_unary_factor=o,inner_source=q,cut_witness_all_other_plus=True,
 rectangle_F8_F4_over_F6_sq=list(map(str,d)),rectangle_descriptive=list(map(float,d)),
 path_distances=[7,8],incoming_log_ratio_oscillation_upper_descriptive=float(diam),
 bound_pair_TV_after_outer_flip_descriptive=float(tv_pair),bound_plaquette_score_shift_descriptive=float(psi),
 rigorous_local_score_shift_upper='1/50',not_global=True),indent=2))
