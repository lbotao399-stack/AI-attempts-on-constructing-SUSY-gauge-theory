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
j=11
e0=4*(2*j+1)*bb(j);e1=e0*(16+2*j)
# Three exact unmarked primitive SU2 edges (not three independent C1 F).
# The two ring primitives share the axial, source-free auxiliary. Angular l
# propagates twice at that junction. The remaining primitive is its free leaf,
# whose source-free radial law never leaves l=0 even with exterior noncentral pins.
ep0=Q(2*729*(2*j+1),prod(range(1,2*j+2,2))**2)
assert ep0*10**9<Q('4e-10')
# Both clean h=6 arms have exactly 14 edges, no source, and all local radial fields.
# Their full pointwise orientation varies by <=2 at the last edge. Tail uses two arms,
# Legendre degeneracy, and geometric shell remainder; score amplification is tiny.
assert D['outer_arm_lengths']==[4,14,14]
outer_tail=Q(2*2*2*5)*bb(2)**14
assert outer_tail*10**10<Q('1e-18')
short_tail=Q(4*(2*4+1))*bb(4)**4
assert short_tail<Q('6e-23')
# At each radial tuple, a fixed m>=3 requires l>=m on every ring edge.
# Use trace norm on a C1 mode matrix and op norm on the rest, then angular
# multiplication sup-norm and common radial-positive normalization.
mag_tail=Q(8*10**16)*bb(3)**9*Q(9,prod(range(1,8,2)))**2
assert mag_tail<Q('6e-22')
# Compound auxiliary pair kernel is source-free. Apply its probability,
# k score and cross-score perturbations channel-by-channel.
epp=ep0*(2*j+100)
M=7;E=2500;S=M*M+M
prim_jets=(ep0,M*ep0,S*ep0,E*ep0+epp,(E*M+M)*ep0+M*epp,(E*S+2*M*M+M)*ep0+S*epp)
tail_all_raw=mag_tail+outer_tail*10**10+short_tail*10**9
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
Err=[ceilq(q+d+tail_all_raw) for q,d in zip((ep[0],ep[1],2*ep[2],ep[3],ep[4],2*ep[5]),prim_jets)]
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
 for row in csv.reader(open(f'native48_orbit_shell_sixth_81_raw_{n}.csv')):
  a=tuple(map(int,row[:4]));q=list(map(Q,row[4:]));assert len(q)==12
  R=[pad(tuple(q[i:i+2]),Q('1e-19')*max(map(abs,q[i:i+2]))) for i in range(0,12,2)]
  X[a]=[R[i] for i in [0,2,4,1,3,5]]
 from itertools import product
 assert set(X)==set(product((1,2,3),repeat=4))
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
def ov(a,b):
 return max(a[0],Q(str(b[0])))<=min(a[1],Q(str(b[1])))
P=Path('native48_orbit_shell_sixth_4ax_exact.json');old=json.loads(P.read_text())['m_source_rows']
matched=0
for k,R in old.items():
 v=tuple(map(int,k.split(',')))
 if min(v)>0:
  assert all(ov(rows[v][i],R[n]) for i,n in [(0,'log_s'),(1,'log_ks'),(2,'log_kss'),(3,'correction_nonzero_s_sk'),(4,'log_k')]);matched+=1
assert matched==6
from itertools import product
reflections=0
for t in product((1,2),repeat=4):
 u=tuple(3-i for i in t)
 if t>=u:continue
 rr=rows[t];tt=rows[u]
 for i in range(5):
  oo=tt[i]
  if i in (0,1):oo=(-oo[1],-oo[0])
  assert max(rr[i][0],oo[0])<=min(rr[i][1],oo[1])
 reflections+=1
assert reflections==8
assert all(v[2][1]<0 for v in rows.values())
assert all((v[0][1]<0 and v[1][1]<0) if k[0]==2 else (v[0][0]>0 and v[1][0]>0) for k,v in rows.items())
o=rows[1,1,1,1];q=rows[3,1,1,1]
assert o[2][1]<q[2][0]
print(json.dumps(dict(actual_axial_legs=D['actual_axial_legs'],actual_attachment_rows=D['actual_attachment_rows'],all81_independently_contracted=True,
 no_symmetry_generated_results=True,independent_signed_reversal_check_pairs=reflections,matched_6_previous_full_m_cases=matched,
 right_odds=43,remaining_other_right_odds_pinned=47,all7_actual_marks=True,actual_native_cycle_edges=20,
 core_l_max_primary_and_replay=[10,11],magnetic_m_cap_in_both=2,magnetic_m_tail_max_relative_raw=float(mag_tail),
 primitive_two_ring_bond_tail_relative_value=float(ep0),raw_overlap_count=486,
 m_source_rows={','.join(map(str,k)):dict(log_s=out(a),log_ks=out(b),log_kss=out(c),correction_nonzero_s_sk=out(d),log_k=out(e)) for k,(a,b,c,d,e) in rows.items()},
 relative_model_error_pads=[float(x) for x in Err],all81_log_kss_envelope=out((min(r[2][0] for r in rows.values()),max(r[2][1] for r in rows.values()))),
 positive_axis_s_and_ks_by_actual_B0=True,full_90_odd_not_claimed=True),indent=2))
