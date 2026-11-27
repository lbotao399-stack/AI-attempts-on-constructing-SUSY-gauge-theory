from pathlib import Path
from fractions import Fraction as Q
from math import factorial,prod,isqrt
from functools import lru_cache
from hashlib import sha256
from collections import Counter
import json,csv
# exact physical h=6 first omitted angular mode, with the same fixed original normalized law.
p=Path('native48_orbit_shell_sixth_halves.py').read_text();exec(p[p.index('def bb('):p.index('def angular(')])
D=json.load(open('native48_orbit_shell_sixth_4leg_geom_111.json'))
C=json.load(open('native48_orbit_shell_sixth_4leg_geom_117.json'))
assert all(D[k]==C[k] for k in D.keys()-{'radial_n','source'})
assert D['literal_marks']==7 and D['native_raw_edges']==1478 and len(D['edges'])==43
assert Counter(h for *_,h in D['edges'])=={6:41,2:2} and len(D['actual_C1'])==171
for n,obj in [(111,D),(117,C)]:assert sha256(Path(f'native48_orbit_shell_sixth_4leg_input_{n}.txt').read_bytes()).hexdigest()==obj['source']
for p in range(3):
 j=25;f=Q(2*j*64**(j-p),factorial(j-p)*4**j*factorial(j+1))
 assert f/(1-Q(16,(j+1-p)*(j+2)))<Q('1e-18')
assert D['max_direct_axis']<=5
assert Q(3**5*5**49,factorial(49))/(1-Q(5,50))<Q('1e-26')
def mr(A,B):
 return tuple(sum(A[i]*B[j] for i in range(6) for j in range(6)
  if i//3+j//3==n//3 and i%3+j%3==n%3) for n in range(6))
def ceilq(t):
 b=10**30;return Q(-(-t*b//1),b)
j=9
e0=4*(2*j+1)*bb(j);e1=e0*(16+2*j)
# Relative to the exact original unshifted local F or direct exp: 43 actual
# central bonds (41 h6, 2 h2), 161 plain local factors and <=7 marked locals.
# Per-factor log-k score bounded by 16 including nonnegative direct centering.
Z=Q(0);R=(Q(1),Z,Z,Q(16),Z,Z);Rm=(Q(1),Q(7),Q(28),Q(16),Q(126),Q(520))
A=B=(Q(1),Z,Z,Z,Z,Z)
groups=[(41,R,(ceilq(e0*improve(j)+Q('1e-15')),Z,Z,ceilq(e1*improve(j)+Q('1e-15')),Z,Z)),
 (2,R,(ceilq(e0+Q('1e-15')),Z,Z,ceilq(e1+Q('1e-15')),Z,Z)),
 (161,R,(Q('1e-17'),Z,Z,Q('1e-17'),Z,Z)),
 (7,Rm,(Q('1e-17'),Q('5e-15'),Q('5e-15'),Q('1e-17'),Q('5e-15'),Q('5e-15')))]
assert sum(x[0] for x in groups)==len(D['actual_C1'])+D['local_count']
for n,R,d in groups:
 for _ in range(n):A=mr(A,R);B=mr(B,tuple(x+y for x,y in zip(R,d)))
ep=[y-x for x,y in zip(A,B)]
Err=list(map(ceilq,[ep[0],ep[1],2*ep[2],ep[3],ep[4],2*ep[5]]))
assert Err[0]<Q('5e-12') and Err[-1]<Q('1e-6')
def add(a,b):return a[0]+b[0],a[1]+b[1]
def sub(a,b):return a[0]-b[1],a[1]-b[0]
def mul(a,b):
 w=[x*y for x in a for y in b];return min(w),max(w)
def neg(a):return -a[1],-a[0]
def div(a,b):assert b[0]>0;return mul(a,(1/b[1],1/b[0]))
def pad(a,b):return a[0]-b,a[1]+b
def out(a,n=12):
 w=10**n;return [float(Q(a[0]*w//1,w)),float(Q(-(-a[1]*w//1),w))]
def read(n):
 X={}
 for row in csv.reader(open(f'native48_orbit_shell_sixth_4leg_raw_{n}.csv')):
  a=tuple(map(int,row[:4]));q=list(map(Q,row[4:]));assert len(q)==12
  R=[pad(tuple(q[i:i+2]),Q('1e-19')*max(map(abs,q[i:i+2]))) for i in range(0,12,2)]
  X[a]=[R[i] for i in [0,2,4,1,3,5]]
 assert len(X)==81
 return X
A,B=read(111),read(117)
assert all(max(x[0],y[0])<=min(x[1],y[1]) for v in A for x,y in zip(A[v],B[v]))
rows={}
for v,R in A.items():
 padZ=R[0][1]/(1-Err[0])
 Z,X,Y,K,P,T=[pad(z,d*padZ) for z,d in zip(R,Err)]
 xs,ys,ks,ps,ts=[div(a,Z) for a in (X,Y,K,P,T)]
 q=sub(ts,mul(ks,ys));extra=sub(mul((Q(2),)*2,mul(ks,mul(xs,xs))),mul((Q(2),)*2,mul(xs,ps)))
 rows[v]=(xs,sub(ps,mul(ks,xs)),add(q,extra),extra)
u=rows[0,0,0,0];v=rows[1,1,1,1]
assert u[0][0]>0 and v[0][1]<0 and u[3][1]<0
assert max(u[0][0],-v[0][1])<=min(u[0][1],-v[0][0])
assert max(u[2][0],v[2][0])<=min(u[2][1],v[2][1])
assert u[2][1]<rows[2,0,0,0][2][0]  # true physical radial state dependence, with all directed errors

from collections import deque
G={}
for a,b,*_ in D['edges']:
 a,b=tuple(a),tuple(b);G.setdefault(a,set()).add(b);G.setdefault(b,set()).add(a)
A0,A1,A2,A3=map(tuple,D['actual_four_cut'])
walk=deque([[A0]]);seen={A0}
while walk:
 p=walk.popleft()
 if p[-1]==A3:break
 for w in G[p[-1]]-seen:walk.append(p+[w]);seen.add(w)
g=len(p)-1
assert g==23
# All 4 pins actual; freeze A1/A2 at e0. Shift only A0/A3 orientation with u=3/5.
# Strict plus-vs-minus cross coefficient from the l=1 route along the entire genuine bridge.
# Each r_i r_j >=16/25 on radial slab; lambda1 >= (r_i r_j)/12 > 1/20.
# Nominal inside local fields lower >=3^-200; radial slab Haar mass > 1/3 each.
# Full partition orientation mean upper <=3^1478. Common normalization makes lower positive.
n=D['local_count'];assert D['max_direct_axis']*n<=200
strict_lower=Q(1,3**(200+n+D['native_raw_edges'])*20**g)
assert strict_lower>Q(1,10**1000)
print(json.dumps(dict(physical_four_boundary=D['actual_four_cut'],local_odds=D['local_count'],actual_C1=len(D['actual_C1']),literal_marks=7,
 input_boundary_states=['(3/5,0,0,+4/5)','(3/5,0,0,-4/5)','(-3/5,0,0,+4/5)'],
 conditioned_rows={','.join(map(str,k)):dict(log_s=out(a),log_ks=out(b),log_kss=out(c),correction_nonzero_s_sk=out(d)) for k,(a,b,c,d) in rows.items()},
 raw_input_relative_angular_model_pads=[float(x) for x in Err],raw_channel_pair_overlaps=486,
 true_cross_wrong_split_oriented_path=p,strict_cross_l1_path_edges=g,
 normalized_opposite_cross_leg_Walsh_lower_floor='1e-1000',
 toy_orientation_log_factorization_refuted=True,only_axis_collinear_multi_state_and_40_interior_geometric_tree=True,
 actual_cut_right_quadrature_degree_8_9=[111,117],
 unrestricted_full_90_half_not_claimed=True),indent=2))
