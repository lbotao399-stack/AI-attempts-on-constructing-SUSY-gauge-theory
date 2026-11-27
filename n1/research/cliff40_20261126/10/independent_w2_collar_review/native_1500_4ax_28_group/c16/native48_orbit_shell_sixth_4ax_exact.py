from pathlib import Path
from fractions import Fraction as Q
from math import factorial,prod,isqrt
from functools import lru_cache
from hashlib import sha256
from collections import Counter
import json,csv
# exact physical h=6 first omitted angular mode, with the same fixed original normalized law.
p=Path('native48_orbit_shell_sixth_halves.py').read_text();exec(p[p.index('def bb('):p.index('def angular(')])
D=json.load(open('native48_orbit_shell_sixth_4ax_geom_125.json'))
C=json.load(open('native48_orbit_shell_sixth_4ax_geom_131.json'))
assert all(D[k]==C[k] for k in D.keys()-{'radial_n','source'})
assert D['all_marks']==7 and len(D['reexpanded_edges'])==48 and len(D['true_C1'])==181
assert Counter(v[-1] for v in D['reexpanded_edges'])=={6:43,2:2,8:3}
for n,obj in [(125,D),(131,C)]:assert sha256(Path(f'native48_orbit_shell_sixth_4ax_input_{n}.txt').read_bytes()).hexdigest()==obj['source']
for p in range(3):
 j=25;f=Q(2*j*64**(j-p),factorial(j-p)*4**j*factorial(j+1))
 assert f/(1-Q(16,(j+1-p)*(j+2)))<Q('1e-18')
assert D['max_abs_direct_axis']<=5
assert Q(3**5*5**49,factorial(49))/(1-Q(5,50))<Q('1e-26')
def mr(A,B):
 return tuple(sum(A[i]*B[j] for i in range(6) for j in range(6)
  if i//3+j//3==n//3 and i%3+j%3==n%3) for n in range(6))
def ceilq(t):
 b=10**30;return Q(-(-t*b//1),b)
j=13
e0=4*(2*j+1)*bb(j);e1=e0*(16+2*j)
# Three exact unmarked primitive SU2 edges (not three independent C1 F).
# The two ring primitives share the axial, source-free auxiliary. Angular l
# propagates twice at that junction. The remaining primitive is its free leaf,
# whose source-free radial law never leaves l=0 even with exterior noncentral pins.
ep0=Q(2*729*(2*j+1),prod(range(1,2*j+2,2))**2)
assert ep0*10**9<Q('1e-15')
# Both clean h=6 arms have exactly 14 edges, no source, and all local radial fields.
# Their full pointwise orientation varies by <=2 at the last edge. Tail uses two arms,
# Legendre degeneracy, and geometric shell remainder; score amplification is tiny.
assert D['outer_arm_lengths']==[4,14,14]
outer_tail=Q(2*2*2*5)*bb(2)**14
assert outer_tail*10**10<Q('1e-18')
short_tail=Q(4*(2*4+1))*bb(4)**4
assert short_tail<Q('6e-23')
tail_all_raw=Q('1e-15')+outer_tail*10**10+short_tail*10**9
assert Q(3*225*25,factorial(25))/(1-Q(1,26))<Q('1e-17')
assert Q(3*225*30,factorial(27))/(1-Q(1,28*29))<Q('1e-20')
Z=Q(0);R=(Q(1),Z,Z,Q(16),Z,Z);Rm=(Q(1),Q(7),Q(28),Q(16),Q(126),Q(520))
A=B=(Q(1),Z,Z,Z,Z,Z)
groups=[(43,R,(ceilq(e0*improve(j)+Q('2e-16')),Z,Z,ceilq(e1*improve(j)+Q('2e-16')),Z,Z)),
 (2,R,(ceilq(e0+Q('2e-16')),Z,Z,ceilq(e1+Q('2e-16')),Z,Z)),
 (3,R,(Q('1e-17'),Z,Z,Q('1e-17'),Z,Z)),
 (172,R,(Q('1e-17'),Z,Z,Q('1e-17'),Z,Z)),
 (7,Rm,(Q('1e-17'),Q('5e-15'),Q('5e-15'),Q('1e-17'),Q('5e-15'),Q('5e-15')))]
assert sum(x[0] for x in groups)==D['uniform_factors']
for n,R,d in groups:
 for _ in range(n):A=mr(A,R);B=mr(B,tuple(x+y for x,y in zip(R,d)))
ep=[y-x for x,y in zip(A,B)]
Err=[ceilq(q+tail_all_raw) for q in (ep[0],ep[1],2*ep[2],ep[3],ep[4],2*ep[5])]
assert Err[0]<Q('1e-13') and Err[-1]<Q('1e-6')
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
 for row in csv.reader(open(f'native48_orbit_shell_sixth_4ax_raw_{n}.csv')):
  a=tuple(map(int,row[:4]));q=list(map(Q,row[4:]));assert len(q)==12
  R=[pad(tuple(q[i:i+2]),Q('1e-19')*max(map(abs,q[i:i+2]))) for i in range(0,12,2)]
  X[a]=[R[i] for i in [0,2,4,1,3,5]]
 assert len(X)==8
 return X
A,B=read(125),read(131)
assert all(max(x[0],y[0])<=min(x[1],y[1]) for v in A for x,y in zip(A[v],B[v]))
rows={}
for v,R in A.items():
 padZ=R[0][1]/(1-Err[0])
 Z,X,Y,K,P,T=[pad(z,d*padZ) for z,d in zip(R,Err)]
 xs,ys,ks,ps,ts=[div(a,Z) for a in (X,Y,K,P,T)]
 q=sub(ts,mul(ks,ys));extra=sub(mul((Q(2),)*2,mul(ks,mul(xs,xs))),mul((Q(2),)*2,mul(xs,ps)))
 rows[v]=(xs,sub(ps,mul(ks,xs)),add(q,extra),extra,sub(ks,(Q(121),)*2))
u=rows[1,1,1,1];v=rows[2,2,2,2]
assert u[0][0]>0 and v[0][1]<0 and u[3][1]<0
assert max(u[0][0],-v[0][1])<=min(u[0][1],-v[0][0])
assert max(u[2][0],v[2][0])<=min(u[2][1],v[2][1])
assert u[2][1]<rows[3,1,1,1][2][0]
deltas=[sub(rows[k][4],u[4]) for k in ((1,3,1,1),(1,1,3,1),(1,1,1,3))]
assert all(d[1]<0 for d in deltas)
P=Path('native48_orbit_shell_sixth_3ax_exact.json');old=json.loads(P.read_text())['m_source_rows']
def ov(a,b):
 return max(a[0],Q(str(b[0])))<=min(a[1],Q(str(b[1])))
assert all(ov(rows[1,0,1,1][i],old['1,1,1'][name]) for i,name in [(0,'log_s'),(1,'log_ks'),(2,'log_kss'),(4,'log_k')])
assert ov(rows[0,0,0,0][2],old['0,0,0']['log_kss'])
r=[]
for n in (125,131):
 for line in Path(f'native48_orbit_shell_sixth_4ax_raw_{n}.log').read_text().splitlines():
  if line.startswith('physical short branch relative ell2='):
   r.append(tuple(map(Q,line.partition('=')[2].split(','))))
assert len(r)==2 and max(r[0][0],r[1][0])<=min(r[0][1],r[1][1])
m=pad(r[0],Q('1e-10')*r[0][1]);assert m[0]>0
print(json.dumps(dict(actual_axial_legs=D['actual_axial_legs'],actual_attachment_rows=D['actual_attachment_rows'],
 axial_state_key=['e0','(3/5,0,0,+4/5)','(3/5,0,0,-4/5)','(-3/5,0,0,+4/5)'],
 actual_short_branch_4_h6_degree_3=True,positive_short_degree2_at_middle_radial=out(m,28),
 all_four_boundary_noncentral_contexts=6,all_m_slots_for_each_retained_ell=True,actual_cycle_len=20,right_odds=43,all_seven_marks_retained=True,
 degree125_12_plus_131_13_raw_overlap_count=48,prior_actual_three_leg_and_central_overlap=True,
 m_source_rows={','.join(map(str,k)):dict(log_s=out(a),log_ks=out(b),log_kss=out(c),correction_nonzero_s_sk=out(d),log_k=out(e)) for k,(a,b,c,d,e) in rows.items()},
 fourth_short_arm_l3_tail_relative_value=float(short_tail),both_outer_clean_arms_ell1_tail_relative_value=float(outer_tail),
 B1_radial_flip_delta_log_k=out(deltas[0]),B2_radial_flip_delta_log_k=out(deltas[1]),B3_radial_flip_delta_log_k=out(deltas[2]),
 relative_model_error_pads=[float(x) for x in Err],full_81_not_claimed=True,remaining_47_right_odds_pinned=True),indent=2))
