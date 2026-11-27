from fractions import Fraction as Q
from math import factorial,prod
import json,csv,sys
from pathlib import Path
d=json.loads(Path('native48_orbit_shell_fifth_cycle_geom.json').read_text())
assert d['cycle_h']==[6,6,2,6,6,6,6,2] and len(d['stars'])==6 and d['radial_n']==129
for p in range(3):
 j=25;f=Q(2*j*64**(j-p),factorial(j-p)*4**j*factorial(j+1))
 assert f/(1-Q(16,(j+1-p)*(j+2)))<Q('1e-18')
assert Q(3**5*5**49,factorial(49))/(1-Q(5,50))<Q('1e-26')
assert Q(23,factorial(23))/(1-Q(1,24*25)*Q(25,23))<Q('1e-20')
def bb(l):return Q(2,2**l*factorial(l+1)*prod(range(1,2*l+2,2)))
# For l>=4 each of seven unmarked edges provides bb(l).
# Marked channels use absolute pointwise bounds <=3 and <=100 after k derivative.
# All other positive factors have |shifted log k derivative|<2000;
# unmarked Legendre channels replace one bb(l) by (16+2*l)*bb(l).
t4=Q(9)*bb(4)**7
assert Q(10**5)*2*t4<Q('1e-34')
# Uniform per-factor scalar absolute-relative errors <=1e-18;
# centered score, isolated tag, and direct products bound aggregate raw error:
# at most 110 factors; in each channel at most one k derivative and one projected ss tag.
ep=Q('1e-18');assert Q(110*4)*ep*(1+ep)**110*2002<Q('1e-11')
def add(a,b):return a[0]+b[0],a[1]+b[1]
def sub(a,b):return a[0]-b[1],a[1]-b[0]
def mul(a,b):
 c=[x*y for x in a for y in b];return min(c),max(c)
def div(a,b):assert b[0]>0;return mul(a,(1/b[1],1/b[0]))
def pad(a,b):return a[0]-b,a[1]+b
def out(a,n=13):
 b=10**n;return [float(Q(a[0]*b//1,b)),float(Q(-(-a[1]*b//1),b))]
rows=[]
for raw in csv.reader(open('native48_orbit_shell_fifth_cycle_raw.csv')):
 assert int(raw[0])==len(rows);z=list(map(Q,raw[1:]));assert len(z)==12
 rows.append([pad(tuple(z[i:i+2]),Q('1e-18')*max(map(abs,z[i:i+2]))) for i in range(0,12,2)])
assert len(rows)==4
cpath=Path('native48_orbit_shell_fifth_cycle_raw_control.csv')
control=False
if cpath.exists():
 a=list(csv.reader(cpath.open()))
 assert len(a)==4
 for i,row in enumerate(a):
  assert int(row[0])==i
  q=list(map(Q,row[1:]))
  assert all(max(l,q[2*j])<=min(h,q[2*j+1]) for j,(l,h) in enumerate(rows[i]))
 control=True
v=[tuple(map(sum,zip(*(x[j] for x in rows)))) for j in range(6)]
z=v[0];err=Q('1.0000001e-11')*z[1]
v=[pad(x,err) for x in v]
z,K,S,SK,Sneg,SKneg=v
Sk=sub(SK,SKneg);S=sub(S,Sneg)
offset=sum(d['direct_h'])+sum(t[0]+3 for t in d['stars'])
k=div(K,z);ss=div(S,z);mix=sub(div(Sk,z),mul(k,ss))
ratio=div(rows[1][0],rows[0][0])
assert 0<ratio[0]<ratio[1]<Q('1e-5')
print(json.dumps(dict(radial_nodes=129,independent_137_rule_all_24_channels_overlap=control,retained_ell=[0,1,2,3],angular_tail_rel_unshifted_val_cap=float(2*t4),four_channel_polynomial_raw_rel_pad=float(err/z[1]),
  full20_all74_partition_interval=[float(x) for x in z],full20_global_k_log_score=out(sub(k,(Q(offset),)*2)),
  full20_isolated_original_1_of_19_marks_log_ss=out(ss),full20_isolated_original_1_of_19_marks_log_kss=out(mix),
  ell1_native_relative_interval=out(ratio,22),fell_back_to_singlet=False,
  same_field_minus_q_zero_condition_not_evaluated=True,complete_all19_sources_not_claimed=True),indent=2))
