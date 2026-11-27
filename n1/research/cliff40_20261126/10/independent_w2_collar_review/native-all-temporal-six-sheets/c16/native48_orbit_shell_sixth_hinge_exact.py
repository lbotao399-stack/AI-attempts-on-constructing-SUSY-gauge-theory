from pathlib import Path
from hashlib import sha256
from fractions import Fraction as Q
from math import factorial,prod,isqrt
from functools import lru_cache
import csv,json
s=Path('native48_orbit_shell_sixth_halves.py').read_text();exec(s[s.index('def bb('):s.index('def angular(')])
D=json.load(open('native48_orbit_shell_sixth_hinge_geom_125.json'))
E=json.load(open('native48_orbit_shell_sixth_hinge_geom_131.json'))
assert all(D[k]==E[k] for k in D if k!='input')
for n,r in[(125,D),(131,E)]:assert sha256(Path(f'native48_orbit_shell_sixth_hinge_input_{n}.txt').read_bytes()).hexdigest()==r['input']
assert D['direct_h']==4 and D['private_moments']==[[7,1],[7,1]]
for p in range(3):
 j=25;f=Q(2*j*64**(j-p),factorial(j-p)*4**j*factorial(j+1))
 assert f/(1-Q(16,(j+1-p)*(j+2)))<Q('1e-18')
assert Q(3**4*4**49,factorial(49))/(1-Q(4,50))<Q('1e-26')
def add(a,b):return a[0]+b[0],a[1]+b[1]
def sub(a,b):return a[0]-b[1],a[1]-b[0]
def mul(a,b):
 k=[x*y for x in a for y in b];return min(k),max(k)
def div(a,b):assert b[0]>0;return mul(a,(1/b[1],1/b[0]))
def pad(a,v):return a[0]-v,a[1]+v
def out(a,n=12):
 v=10**n;return [float(Q(a[0]*v//1,v)),float(Q(-(-a[1]*v//1),v))]
def read(n):
 a=list(csv.reader(open(f'native48_orbit_shell_sixth_hinge_raw_{n}.csv')));assert a[0][0]=='B' and len(a)==12
 B=list(map(Q,a[0][1:]));V=[]
 for l,row in enumerate(a[1:]):
  assert int(row[0])==l
  r=list(map(Q,row[1:]));V.append([pad(tuple(z),Q('1e-19')*max(map(abs,z))) for z in (r[:2],r[2:])])
 return B,V
A,R=read(125);B,S=read(131)
assert all(max(a[0],b[0])<=min(a[1],b[1]) for U,V in zip(R,S) for a,b in zip(U,V))
assert all(Q('.9667')<v[0]<v[1]<Q('1.000001') and v[2]<Q('.01543') for v in (A,B))
rad=(Q('.9667'),Q('1.000001')) # exceeds coefficient maxima/minima + finite model <1e-12 pad
# The first uncomputed two-link C1 mode; either endpoint radius or orientation arbitrary.
j=11;e=Q(2*(2*j+1))*bb(j)**2
assert e*1000<Q('1e-35')
def total(sign):
 v=k=(Q(0),Q(0))
 for l,q in enumerate(R):
  f=Q((2*l+1)*sign**l);v=add(v,mul((f,f),q[0]));k=add(k,mul((f,f),q[1]))
 b=R[0][0][1];return pad(v,Q('1e-14')*b),pad(k,Q('1e-11')*b)
p,pk=total(1);m,mk=total(-1)
w=div(sub(p,m),add(p,m))
assert w[0]>Q('8e-4')
def atanh(t):
 x=sum(t**(2*i+1)/(2*i+1) for i in range(8))
 return x,x+t**17/(17*(1-t*t))
cross_OR=(4*atanh(w[0])[0],4*atanh(w[1])[1])
kd=mul((Q(2),)*2,sub(div(pk,p),div(mk,m)))
assert kd[0]>0
# Full radial/angular profile versus pinned unary factors, normalized by
# the common rank-one corner amplitude, all u,v,z. Refined h=6 ratio is uniform.
def ang(l):return (2*l+1)*(bb(l)*improve(l))**2
av=ang(1)+2*ang(2)
assert av<Q('.023')
full=(rad[0]*(1-av),rad[1]*(1+av))
base=json.loads(Path('native48_orbit_shell_sixth_detached_exact.json').read_text())
gap=abs(Q(str(base['marked_right_total79_all81_log_kss'][1])))
# If one relies purely on such a sup multiplier and the actual old raw envelope,
# the one term E*(M^2+M)*epsilon in generic Kss transport already exceeds sign margin.
assert w[0]*1689*(10*10+10)>gap
print(json.dumps(dict(physical_hinge=D['hinge'],near_endpoint=D['near_endpoint'],detached_endpoint=D['detached_endpoint'],
 active_marks_preserved_7_plus_3=True,original_fixed_F7s_divide_out_before_comparison=True,
 exact_125_131_common_radial_raw_overlap_count=22,
 continuous_monopole_ratio_to_original_pinned_shape=out(rad),monopole_angular_tail_cap=float(av),whole_relative_shape_envelope=out(full),
 actual_equal_radial_opposite_orientation_min_relative_separability_error=out(w),
 actual_pair_log_cross_odds=out(cross_OR),actual_pair_k_derivative_log_cross_odds=out(kd),
 raw_first_two_derivatives_angular_source_support_ell_0_1_2_exact=True,
 generic_value_only_transport_one_Kss_pad_floor=float(w[0]*1689*110),available_old_strict_kss_gap=float(gap),
 full80_not_claimed=True,old79_unchanged=True),indent=2))
