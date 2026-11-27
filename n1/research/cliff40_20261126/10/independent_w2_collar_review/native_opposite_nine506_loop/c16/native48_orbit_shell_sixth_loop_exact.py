from pathlib import Path
from hashlib import sha256
from fractions import Fraction as Q
from math import factorial,prod
from collections import Counter
import json,csv
D=json.load(open('native48_orbit_shell_sixth_loop_geom_125.json'));T=json.load(open('native48_orbit_shell_sixth_loop_geom_131.json'))
assert all(D[k]==T[k] for k in D if k!='source')
for n,obj in [(125,D),(131,T)]:assert sha256(Path(f'native48_orbit_shell_sixth_loop_input_{n}.txt').read_bytes()).hexdigest()==obj['source']
assert len(D['cycle_physical'])==20 and len(D['reexpanded_cyclic_vertices'])==11 and D['all_marks']==7
assert len(D['true_C1'])==181 and D['local_odd_released']==43 and D['uniform_factors']==227
for p in range(3):
 j=25;f=Q(2*j*64**(j-p),factorial(j-p)*4**j*factorial(j+1))
 assert f/(1-Q(16,(j+1-p)*(j+2)))<Q('1e-18')
assert D['max_abs_direct_axis']<=5
assert Q(3**5*5**49,factorial(49))/(1-Q(5,50))<Q('1e-17')
assert max(Counter(q[-1] for q in D['reexpanded_edges']))==8
E={frozenset(map(tuple,(a,b))):h for a,b,_,h in D['reexpanded_edges']}
C=[tuple(v) for v in D['reexpanded_cyclic_vertices']]
h=Counter(E[frozenset((a,b))] for a,b in zip(C,C[1:]+C[:1]))
assert h[6]+h[2]==9 and h[8]==2
def bb(l):return Q(2,2**l*factorial(l+1)*prod(range(1,2*l+2,2)))
def ba(l):return Q(9,prod(range(1,2*l+2,2)))
# Each term divided by same original value-sector radial trace: 9 old true F and 2 true SU2 primitive edges.
# Four sectors omitted from l>=4, all marker response elsewhere at single attached branch.
ang=Q(2*(2*4+1))*bb(4)**9*ba(4)**2
assert ang*10**12<Q('1e-42')
def mr(A,B):
 return tuple(sum(A[i]*B[j] for i in range(6) for j in range(6)
  if i//3+j//3==n//3 and i%3+j%3==n%3) for n in range(6))
eps=Q('1e-17');merr=Q('5e-15');z=Q()
R=(Q(1),z,z,Q(16),z,z);Rm=(Q(1),Q(7),Q(28),Q(16),Q(126),Q(520))
A=B=(Q(1),z,z,z,z,z)
for n,X,e in ((220,R,(eps,z,z,eps,z,z)),(7,Rm,(eps,merr,merr,eps,merr,merr))):
 for _ in range(n):A=mr(A,X);B=mr(B,tuple(a+b for a,b in zip(X,e)))
def ceilq(t):v=10**26;return Q(-(-t*v//1),v)
er=[b-a for a,b in zip(A,B)];pads=list(map(ceilq,[er[0]+ang,er[3]+ang*10**12,2*er[2]+ang*10**12,2*er[5]+ang*10**12]))
def add(a,b):return a[0]+b[0],a[1]+b[1]
def sub(a,b):return a[0]-b[1],a[1]-b[0]
def mul(a,b):
 v=[x*y for x in a for y in b];return min(v),max(v)
def div(a,b):assert b[0]>0;return mul(a,(1/b[1],1/b[0]))
def pad(a,e):return a[0]-e,a[1]+e
def out(a,n=12):
 b=10**n;return [float(Q(a[0]*b//1,b)),float(Q(-(-a[1]*b//1),b))]
def read(n):
 H={}
 for line in csv.reader(open(f'native48_orbit_shell_sixth_loop_raw_{n}.csv')):
  a,b,l=map(int,line[:3]);r=list(map(Q,line[3:]));assert len(r)==8
  H[a,b,l]=[pad(tuple(r[q:q+2]),Q('1e-19')*max(map(abs,r[q:q+2]))) for q in range(0,8,2)]
 return H
A,B=read(125),read(131);assert len(A)==80 and len(B)==96
assert all(max(a[0],b[0])<=min(a[1],b[1]) for k,X in A.items() for a,b in zip(X,B[k]))
def merge(A0,n):
 X=[(Q(),Q())]*4
 for y in A0:
  X=[add(a,b) for a,b in zip(X,y)]
 s=X[0][1]/(1-pads[0])
 z,k,ss,kss=[pad(a,p*s) for a,p in zip(X,pads)]
 L=div(k,z);T=div(ss,z)
 return z,sub(L,(Q(121),)*2),T,sub(div(kss,z),mul(L,T))
ans={}
for c in range(16):
 now,old=[merge([A[c,j,l] for l in range(1 if j else 4)],c) for j in (0,1)]
 mode_rel=div(A[c,0,1][0],A[c,0,0][0])
 # Individual eligible l1 and l0 value sector relative finite-degree model error <1e-10.
 # Positive analytic terms, extracting r_u*r_v at l1, allow this bound independently of tiny trace ratio.
 padmode=Q('1e-10')*mode_rel[1]
 m=pad(mode_rel,padmode)
 assert m[0]>0 and m[1]<Q('1e-12')
 ans[str(c)]=dict(new_log_k=out(now[1]),new_log_ss=out(now[2]),new_log_kss=out(now[3]),old_log_kss=out(old[3]),
  kss_delta=out(sub(now[3],old[3])),k_delta=out(sub(now[1],old[1])),matched_Z_new_over_both_old_pinned=out(div(now[0],old[0])),
  winding_ell1_over_ell0=out(m,48))
assert all(u['k_delta'][1]<0 for u in ans.values())
print(json.dumps(dict(actual_20_edge_physical_cycle=D['cycle_physical'],local_odd=43,C1=181,retained_marks=7,
  only_ring_site_receiving_source=D['only_marked_ring_site'],winding_angular_tail_relative_value=float(ang),arbitrary_axis_pins_not_evaluated=True,
  states_are_16_center_quaternion_sign_masks=True,remaining_right_odds=47,same_original_law_new_vs_fixed_e0=True,
  independent_131_mode4_raw_overlap_count=320,directed_raw_relative_error_pads=[float(x) for x in pads],state_receipts=ans),indent=2))
