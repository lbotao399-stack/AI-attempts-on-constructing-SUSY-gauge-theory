from collections import Counter,deque,defaultdict
from itertools import product
from fractions import Fraction as Q
from native48_polymer import nb,neighbors,edge
from native48_nonflat import qsign
from native48_pilot import R
import json
x=(4,5,5,3); d=1; y=nb(x,d,1)
P={x,y}; B={z for u in P for z in neighbors(u)}-P
BF={(b,g) for b in B for g in neighbors(b) if g not in B|P}
BE={edge(b,z)[0] for b in B for z in neighbors(b) if z in B}
G={g for b,g in BF}
p=min(G); seen={p}; queue=deque([p])
while queue:
 for z in neighbors(queue.popleft()):
  if z not in seen and z not in P|B:seen.add(z);queue.append(z)
assert (len(B),len(BE),len(BF),len(G),len(seen))==(14,6,86,50,65520)
def sig(b,g):
 e=edge(b,g)[0]
 return qsign(e[:4],e[4],0,1)
groups=defaultdict(list)
for b,g in BF:groups[g].append(b)
assert sorted(map(len,groups.values())).count(2)==36
def U(W):
 return sum(sum(sig(b,g)*W[b] for b in S)**2 for g,S in groups.items())
w0={b:1 for b in B}; fix=min(B)
w1=w0|{fix:-1}
assert U(w0)!=U(w1)
left={b:sig(x,b) for b in B if b in neighbors(x)}
right={b:sig(y,b) for b in B if b in neighbors(y)}
base=left|right
f0=(3,5,5,3);f1=(4,4,5,3)
variants=[base|{v:-base[v]} for v in (f0,f1)]
def ab(w):
 return tuple(sum(w[b]*s for b,s in D.items()) for D in (left,right))
assert all(ab(w)==(5,7) for w in variants)
assert [Q(U(w),8) for w in variants]==[Q(65,4),Q(67,4)]
# Reflections in the four site coordinates, with axis 1 through the bond midpoint.
C=(8,11,10,6)
def refl(e,mask):
 z,i=e[:4],e[4]
 return tuple((C[j]-z[j]-(j==i))%16 if mask>>j&1 else z[j] for j in range(4))+(i,)
def orb(e):return {refl(e,m) for m in range(16)}
# Burnside on all positive edges. For reflection axes other than edge direction,
# 2x=C is solvable iff C even; along direction replace C by C-1.
def burn():
 return sum(sum((0 if any((C[j]-(j==i))%2 for j in range(4) if m>>j&1) else 2**m.bit_count()*16**(4-m.bit_count())) for i in range(4)) for m in range(16))//16
total=burn()
cutedges={edge(b,g)[0] for b,g in BF}
assert len({min(orb(e)) for e in cutedges})==len({min(orb(e)) for e in cutedges if orb(e)<=cutedges})
print(json.dumps(dict(blanket_vertices=len(B),internal_blanket_edges=len(BE),cut_edges=len(BF),distinct_ferior_cut_neighbors=len(G),interior_vertices=len(seen),interior_components=1,shared_exterior_neighbors=36,exact_k2_coefficients=[str(Q(U(w),8)) for w in (w0,w1)],flipped_b=list(fix),same_pair_gram=[25,49,35],same_gram_cavity_k2=[str(Q(U(w),8)) for w in variants],same_gram_spoke_flipped=[list(f0),list(f1)],blanket_cut_edge_orbits=len({min(orb(e)) for e in cutedges}),all_energy_edge_orbits=total,external_energy_edge_orbits=total-len({min(orb(e)) for t in P for z in neighbors(t) for e,_ in [edge(t,z)]})),indent=2))
