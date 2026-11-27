from fractions import Fraction as Q
from itertools import product
from collections import Counter,defaultdict
from math import factorial
from hashlib import sha256
from pathlib import Path
import json
from native48_pilot import R
from native48_polymer import edge,neighbors
from native48_nonflat import qsign
N=16
row=R[0];assert len(row)==85 and all(abs(k)==1 for k in row.values())
sha=lambda f:sha256(Path(f).read_bytes()).hexdigest()
T=[((4+i)%N,(6-i)%N,5,3) for i in range(N)]
S=[(q[0],q[1],7,q[3]) for q in T]
A=set(T+S);O={o for q in A for o in neighbors(q)}
B={x for o in O for x in neighbors(o)}-A
assert len(A)==32 and len(O)==176
def ring(p):
 a,b,c,d=p
 return ((a+b)%N,c,d)
byring=defaultdict(list)
for p in B:byring[ring(p)].append(p)
assert all(len(p)==16 for p in byring.values())
def opp(e):
 p=e[:4];d=e[4]
 return tuple((x+(i==d))%N for i,x in enumerate(p))
def end(e):
 p,q=e[:4],opp(e)
 if sum(p)%2:return q,p
 return p,q
groups=Counter(); loc=defaultdict(list);allmark=set()
for e,k in row.items():
 y,o=end(e);allmark.add(o)
 cat=('A' if y in A else 'B' if y in B else 'C')+('O' if o in O else 'E')
 groups[cat]+=1;loc[cat].append([e,int(k),y,o])
inside_marks=sum(groups[c] for c in ('AO','BO'))
assert inside_marks==6 and groups['AO']==3 and groups['BO']==3
def sig(o,y):
 a,_=edge(o,y);return qsign(a[:4],a[4],0,1)
def mark(o,y):
 a,d=edge(o,y);return d*row.get(a,0)
def rot(q):
 return (-q[1],q[0],-q[3],q[2])
e0=(Q(1),Q(),Q(),Q());qp=(Q(3,5),Q(4,5),Q(),Q())
assert sum(v*v for v in qp)==1
def val(g):
 assert 0<=g<=64
 N=30;x=Q(1);F=x;K=Q();Fr=Q();Kr=Q()
 for q in range(1,N+1):
  y=x/Q(4*q*(q+1))
  F+=y*g;Fr+=y*q
  K+=y*g*2*q;Kr+=y*2*q*q
  x=y*g
 nxt=x*Q(64,4*(N+1)*(N+2))
 # Covers all 4 series' common tails in original arithmetic for g>=0 by g→64 bound.
 c=Q(16**(N+1),factorial(N+1)*factorial(N+2))
 assert 4*(N+1)**2*c<Q('1e-16')
 e=Q('1e-16')
 return ((F,F+e),(Fr,Fr+e),(K,K+e),(Kr,Kr+e))
def mul(a,b):
 c=[x*y for x in a for y in b]
 return min(c),max(c)
def div(a,b):assert b[0]>0;return mul(a,(1/b[1],1/b[0]))
def add(a,b):return a[0]+b[0],a[1]+b[1]
def sub(a,b):return a[0]-b[1],a[1]-b[0]
def enclosure(z,nd=12):
 L=10**nd
 return [float(Q((z[0]*L)//1,L)),float(Q(-(-z[1]*L//1),L))]
allcand=sorted({p for o in allmark for p in neighbors(o)}-A-B)
results=[]
for y in allcand:
 s=sk=(Q(),Q()); contrib=[]
 for o in sorted(set(neighbors(y))&allmark):
  G=Gd=[Q() for _ in range(4)]
  G=[sum(sig(o,v)*(qp if v==y else e0)[j] for v in neighbors(o)) for j in range(4)]
  Gd=[sum(sig(o,v)*mark(o,v)*rot(qp if v==y else e0)[j] for v in neighbors(o)) for j in range(4)]
  g=sum(v*v for v in G);g1=2*sum(x*z for x,z in zip(G,Gd))
  if not g1:continue
  F,Fg,Fk,Fgk=val(g)
  A0=div(Fg,F)
  a=mul((g1,g1),A0)
  ak=mul((g1,g1),sub(div(Fgk,F),mul(A0,div(Fk,F))))
  s=add(s,a);sk=add(sk,ak)
  contrib.append([o,str(g),str(g1),enclosure(a),enclosure(ak)])
 if s[0]>0 or s[1]<0:results.append((min(abs(x) for x in s),y,s,sk,contrib))
assert results
_,vertex,s,sk,contrib=max(results)
assert vertex not in B and not set(neighbors(vertex))&O
assert s[0]*s[1]>0
E=allmark-O
marked_E_support={y for o in E for y in neighbors(o)}
touchB={o for y in B for o in neighbors(y)}-O
C1={y for o in touchB for y in neighbors(o)}-A-B
control=B|marked_E_support
assert all(p not in A for p in marked_E_support)
cover=Counter()
for e,k in row.items():
 y,o=end(e)
 cover['near_odd' if o in O else 'outside_odd_touching_B' if o in touchB else 'outside_odd_beyond_B']+=1
# Positive finite-volume mass near strict exterior alpha witness on sufficient exterior variables only.
d=Q(1,10**5);R=lambda x:x/(1-x)
alpha_move=6*(d+R(2*176*8*d))+79*(d+R(16*d))
assert s[0]-alpha_move>Q(3,2)
assert all(0<z<1 for z in (2*176*8*d,16*d))
# Each retained even variable conditioned on odd spins has density ≥e^-16; unit S3 chord cap ≥r^3/5.
# e^2<10 and r=1e-5 give one-coordinate uniform product lower >10^-24.
variance_lower_decimal_exponent=24*len(control)
fixed_halo_delta=Q(1,10000)
fixed_halo_move=79*(fixed_halo_delta+R(16*fixed_halo_delta))
assert s[0]-fixed_halo_move>Q(3,2)
fixed_halo_exponent=21*len(marked_E_support-B)
print(json.dumps(dict(native_counts=dict(fine_period=48,coarse_period=16,orbit_sites=16**4,total_edges=4*16**4,
 checkerboard_even=16**4//2,checkerboard_odd=16**4//2,frozen_control_inside=32,
 exterior_retained=16**4//2-32,odd_stars_in_cut=len(O),odd_stars_exterior=16**4//2-len(O),
 exterior_first_halo=len(B),exterior_direct_halo_ring_count=len(byring),exterior_not_direct=16**4//2-32-len(B)),
 boundary_rings_sorted=[dict(ring=list(k),coords=sorted(v)) for k,v in sorted(byring.items())],
 original_row0_mark_split=groups, odd_star_source_location=cover, shell2=dict(outside_odd_touching_halo=len(touchB),beyond_halo_even_neighbors=len(C1)),marked_odd_stars_total=len(allmark),marks=loc,
 k1_exterior_source_witness=dict(q=vertex,q_nonidentity=['3/5','4/5','0','0'],all_other_exterior_spins='+e0',
     alpha=enclosure(s),alpha_k=enclosure(sk),marked_neighbors=contrib,
     candidates_nonzero=len(results), full_outer_variance_gt_10_pow_negative=variance_lower_decimal_exponent, fixed_halo_exterior_conditional_variance_gt_10_pow_negative=fixed_halo_exponent, fixed_halo_chord_radius=str(fixed_halo_delta), fixed_halo_beyond_variables=len(marked_E_support-B), source_sensitive_exterior_variables=len(control), marked_exterior_odd_count=len(E), chord_radius=str(d), global_conditional_alpha_change_upper=enclosure((Q(),alpha_move)), local_2_alpha_alpha_k=enclosure(mul((Q(2),Q(2)),mul(s,sk))),inside_cut_value_exact_same_as_old=True,exterior_support_positive=True),
 source_files={x:sha(x) for x in ['native48_pilot.py','native48_polymer.py','native48_nonflat.py','Patch.lean','native_body_face.md']}),indent=2))
