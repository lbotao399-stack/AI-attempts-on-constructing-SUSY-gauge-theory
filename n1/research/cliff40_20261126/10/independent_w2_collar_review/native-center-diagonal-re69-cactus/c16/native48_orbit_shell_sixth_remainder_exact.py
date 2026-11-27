from pathlib import Path
from fractions import Fraction as Q
from hashlib import sha256
from math import factorial,isqrt,prod
from functools import lru_cache
import csv,json
src=Path('native48_orbit_shell_sixth_halves.py').read_text();exec(src[src.index('def bb('):src.index('def angular(')])
geo=[json.loads(Path(f'native48_orbit_shell_sixth_remainder_geom_{n}.json').read_text()) for n in (125,131)]
G=geo[0]
assert all(G[k]==geo[1][k] for k in G.keys()-{'n','input'})
for n,obj in zip((125,131),geo):
 assert sha256(Path(f'native48_orbit_shell_sixth_remainder_input_{n}.txt').read_bytes()).hexdigest()==obj['input']
assert len(G['actual_independent_26_leftover'])==26 and len(G['physical_new_C1'])==82
assert all(len(x)==7 for x in G['clean_restricted_pipes']) and G['actual_prefixes_h6_no_sources']
bounds=[]
for n in (125,131):
 R=list(csv.reader(open(f'native48_orbit_shell_sixth_remainder_raw_{n}.csv')))
 assert len(R)==2
 for a,r in enumerate(R):
  assert int(r[0])==a;e,h,k=map(Q,r[1:4]);assert 0<=e<Q('2.4e-12') and 0<=h<Q('9.5e-10') and 0<k<165
  bounds.append([float(e),float(h),float(k)])
# Pointwise positive-series model errors (not a coefficient-transport assumption).
for p in range(3):
 j=25;f=Q(2*j*64**(j-p),factorial(j-p)*4**j*factorial(j+1))
 assert f/(1-Q(16,(j+1-p)*(j+2)))<Q('1e-18')
assert Q(3**5*5**49,factorial(49))/(1-Q(5,50))<Q('1e-26')
assert max(48+48+24*len(r)+1 for h,r in G['terms'])<=249
from functools import partial
def up(x,n=30):
 a=10**n;return Q(-(-x*a//1),a)
q=Q('1e-17')
assert (1+q)**35-1<Q('1e-15')
assert 35*2000*q*(1+q)**35<Q('1e-11')
e0=Q('3e-12');e1=Q('1.1e-9');ss=Q(495) # cap derivative of the rank-one radial polynomial profile
def am(l):return up(bb(l)*improve(l))
def at(l):return (2*l+1)*am(l)**6
A=up(at(1)+2*at(2));Ak=up(at(1)*(512+6*(16+2))+2*at(2)*(512+6*(16+4)))
# Complete pointwise open pipe after angular remainder; derivative is for ratio
# to the separable fixed positive model, not unnormalized branch derivative.
eps=up(e0+(1+e0)*A)
epsk=up(e1+(1+e0)*Ak+ss*eps)
# Both ray errors multiply under arbitrary positive, same normalization distal law.
a=up((1+eps)**2-1);b=up(2*epsk*(1+eps))
# Distal law score cap: <=263 C1×8 +69*8 direct + two log B scores <=2*330.
assert 263*8+69*8+2*330<4000
b=up(b+2*4000*a)
# After dividing out s-independent distal partition, ratio between old/new.
d0=up(2*a/(1-a));d1=up(2*b*(1+a)/(1-a)**2)
M=Q(7);S=M*M+M;E=Q(G['old_centered_primitive_budget']);assert E==1689
err=(d0,M*d0,S*d0,E*d0+d1,(E*M+M)*d0+M*d1,(E*S+2*M*M+M)*d0+S*d1)
def add(a,b):return a[0]+b[0],a[1]+b[1]
def sub(a,b):return a[0]-b[1],a[1]-b[0]
def mul(a,b):
 k=[x*y for x in a for y in b];return min(k),max(k)
def div(a,b):assert b[0]>0;return mul(a,(1/b[1],1/b[0]))
def pad(a,e):return a[0]-e,a[1]+e
def out(a,n=12):
 b=10**n;return [float(Q(a[0]*b//1,b)),float(Q(-(-a[1]*b//1),b))]
def jet(Z):
 z,x,y,k,p,t=Z;S,Y,K,P,T=[div(q,z) for q in (x,y,k,p,t)]
 return sub(sub(T,mul(K,Y)),mul((Q(2),)*2,mul(S,sub(P,mul(K,S)))))
base=Path('native48_orbit_shell_sixth_81_exact.json');B=json.loads(base.read_text())
errs=[up(Q(str(x))*(1+Q('1e-14'))+Q('1e-25')) for x in B['relative_model_error_pads']]
rows={}
for row in csv.reader(open('native48_orbit_shell_sixth_81_raw_125.csv')):
 a=tuple(map(int,row[:4]));q=list(map(Q,row[4:]))
 v=[pad(tuple(q[i:i+2]),Q('1e-19')*max(map(abs,q[i:i+2]))) for i in (0,4,8,2,6,10)]
 Zup=v[0][1]/(1-errs[0]);Z=[pad(t,(e+d)*Zup) for t,e,d in zip(v,errs,err)]
 r=jet(Z)
 rows[a]=r
assert len(rows)==81
r=(min(x[0] for x in rows.values()),max(x[1] for x in rows.values()))
print(json.dumps(dict(base81_receipt=sha256(base.read_bytes()).hexdigest(),literal_released_right_remainder_odds=26,
 right_odd_count_after_this_release=69,remaining_other_right_odds_pinned=21,additional_actual_source_free_C1=82,
 actual_original_marks_unchanged=7,physical_pipe_lengths=[6,6],bivariate_Bernstein_degree=24,
 independent_125_131_two_pipe_coefficient_bound_computations=bounds,uniform_one_pipe_angular_value_relative_cap=float(A),
 uniform_pipe_sep_relative_value_cap=float(eps),uniform_pipe_sep_k_ratio_error_cap=float(epsk),
 distal_conditioned_coupled_score_cap=4000,whole_relative_value_k_error=[float(d0),float(d1)],
 original_six_raw_errors=list(map(float,err)),new69_all81_log_Kss_envelope=out(r),new69_allplus_log_kss=out(rows[1,1,1,1]),
 sign_proved=r[1]<0,same_81_anchors_not_new_runs=True,actual_26_Haar_release_covered_as_arbitrarily_coupled_positive_distal_law=True,
 absolute_69_partition_not_numerically_claimed=True),indent=2))
assert r[1]<0
