from fractions import Fraction as Q
from math import factorial,tanh,sqrt
from collections import Counter,defaultdict
from native48_polymer import nb,neighbors,edge
from native48_nonflat import qsign
import json
L=16
def shift(x,n=1):return ((x[0]+n)%L,(x[1]-n)%L,x[2],x[3])
def rs(x):return ((x[0]+x[1])%L,x[2],x[3])
z=(3,7,5,3)
path=[shift(z,n) for n in range(5)]
V={shift(z,n) for n in range(L)}
old_odd={(4,5,5,3),(5,6,5,3)}
assert set(path[1:3])=={(4,6,5,3),(5,5,5,3)}
assert set(neighbors(path[1]))&set(neighbors(path[2]))==old_odd
P={edge(a,b)[0] for a in old_odd for b in path[1:3]}
assert sum(qsign(e[:4],e[4],0,1)==-1 for e in P)==1
O={o for v in V for o in neighbors(v)}
F=Counter(len(set(neighbors(o))&V) for o in O)
assert F=={1:64,2:32}
A=Counter()
outside=set()
for o in O:
 U=set(neighbors(o));m=len(U&V)
 for b in U-V:
  outside.add(b);A[rs(b)]+=m
assert all(a!=rs(z) for a in A)
N=Counter()
for o in {q for a in path for q in neighbors(a)}:
 hits=sorted(path.index(a) for a in set(neighbors(o))&set(path))
 assert len(hits)<=2 and (len(hits)<2 or hits[1]==hits[0]+1)
 if len(hits)==2:N[hits[0]]+=1
assert N=={i:2 for i in range(4)}
e=sum(Q(1,factorial(n)) for n in range(19))+Q(2,factorial(19))
g=(e-1)/(e+1); assert 2*g<1
s=sqrt(1-4*float(g)**2);r=(1-s)/(2*float(g))
green=lambda d:(r**d+r**(L-d))/((1-r**L)*s)
record=dict(rings=16**4//2//L,sites_per_ring=L,ring_id=rs(z),actual_path=path,
 original_cut_plaquette_edges=sorted(P),actual_ring_odd_hist=F,outer_rings=len(A),outside_sites=len(outside),
 external_ring_multiplicity=sorted(A.items()),outer_ring_multiplicity_hist=Counter(A.values()),
 coarse_amplitude_feedback_majorant=sum(tanh(m/4) for m in A.values()),
 exact_single_ring_row_upper=str(2*g),illustrative_green_d0=green(0),illustrative_green_d8=green(8),
 ring_lift_not_certified=True)
print(json.dumps(record,indent=2))
