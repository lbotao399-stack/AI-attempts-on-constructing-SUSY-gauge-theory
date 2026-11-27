from fractions import Fraction as Q
from math import factorial,prod
import json,csv
from pathlib import Path
D=json.loads(Path('native48_orbit_shell_fifth_all19_geom.json').read_text())
assert D['source_marks']==19 and len(D['stars'])==6
for p in range(3):
 j=25;f=Q(2*j*64**(j-p),factorial(j-p)*4**j*factorial(j+1))
 assert f/(1-Q(16,(j+1-p)*(j+2)))<Q('1e-18')
assert Q(3**5*5**49,factorial(49))/(1-Q(5,50))<Q('1e-26')
assert Q(23,factorial(23))/(1-Q(1,24*25)*Q(25,23))<Q('1e-20')
assert Q(24*23,factorial(24))/(1-Q(1,25*26)*Q(26,24)**2)<Q('1e-20')
def bb(l):return Q(2,2**l*factorial(l+1)*prod(range(1,2*l+2,2)))
assert Q(10**14)*2*bb(3)**7<Q('1e-13')
# Primitive Taylor coefficient majorants relative to native base factor; the s² coefficient is half ss.
# Use exact post-rephasing source and gauge-shift amplitude maxima, not observed loss.
assert max(abs(a) for h,a,b in D['direct'])<=2
assert max(abs(b) for h,a,b in D['direct'])<=2
assert max(abs(a) for f in D['unaries'] for h,a,b,c in f)<=16
assert max(abs(b) for f in D['unaries'] for h,a,b,c in f)<=32
R=tuple(map(Q,(1,16,512,32,2048,50000)))
delta=Q('5e-15')
# Multiplicative zero-base error is materially tighter than first/mixed order majorants.
d=(Q('1e-18'),delta,delta,Q('1e-18'),delta,delta)
def ringmul(A,B):
 return tuple(sum(A[i]*B[j] for i in range(6) for j in range(6)
  if i//3+j//3==n//3 and i%3+j%3==n%3) for n in range(6))
a=b=(Q(1),0,0,0,0,0)
for _ in range(112):
 a=ringmul(a,R);b=ringmul(b,tuple(x+y for x,y in zip(R,d)))
ep=[y-x for x,y in zip(a,b)]
pad_rel=[ep[0]+Q('1e-13'),ep[3]+Q('1e-13'),2*ep[2]+Q('1e-13'),2*ep[5]+Q('1e-13')]
assert max(pad_rel)<Q('1e-4')
def add(a,b):return a[0]+b[0],a[1]+b[1]
def sub(a,b):return a[0]-b[1],a[1]-b[0]
def mul(a,b):
 q=[x*y for x in a for y in b];return min(q),max(q)
def div(a,b):assert b[0]>0;return mul(a,(1/b[1],1/b[0]))
def pad(a,e):return a[0]-e,a[1]+e
def outward(a,n=12):
 b=10**n;return [float(Q(a[0]*b//1,b)),float(Q(-(-a[1]*b//1),b))]
def read(file):
 x=[]
 for row in csv.reader(open(file)):
  q=list(map(Q,row));assert len(q)==4
  x.append(tuple(pad(tuple(q[i:i+2]),Q('1e-19')*max(map(abs,q[i:i+2]))) for i in (0,2)))
 assert len(x)==5
 return x
def calc(R,control=False):
 z,k=R[0];zz=z[1]
 S,SK=(0,0),(0,0)
 for a,b in R[1:]:S=add(S,a);SK=add(SK,b)
 z,k,S,SK=[pad(x,p*zz) for x,p in zip((z,k,S,SK),pad_rel)]
 v=div(S,z);kk=div(k,z);m=sub(div(SK,z),mul(kk,v))
 return v,m,sub(kk,(Q(110),)*2)
R=read('native48_orbit_shell_fifth_all19_raw.csv');v,m,k=calc(R)
assert m[1]<0
REF=read('native48_orbit_shell_fifth_all19_tag_control.csv')
assert all(zz[0]<=0<=zz[1] for idx in (1,2,4) for zz in REF[idx])
iso=calc(REF)[1]
old=json.loads(Path('native48_orbit_shell_fifth_cycle_exact.json').read_text())['full20_isolated_original_1_of_19_marks_log_kss']
assert max(iso[0],Q(str(old[0])))<=min(iso[1],Q(str(old[1])))
C=read('native48_orbit_shell_fifth_all19_control.csv')
assert all(max(x[0],y[0])<=min(x[1],y[1]) for X,Y in zip(R,C) for x,y in zip(X,Y))
z,k0=R[0]
diag_mix={s:outward(sub(div(b,z),mul(div(k0,z),div(a,z)))) for s,(a,b) in zip(('site_diagonal','between_sites','tag_diagonal','site_tag_cross'),R[1:])}
print(json.dumps(dict(source_marks=19,full20_log_ss=outward(v),full20_log_kss=outward(m),full20_log_k=outward(k),
  raw_centred_composition_diagnostic_log_kss=diag_mix,per_channel_uncertainty_relative_to_Z=[float(x) for x in pad_rel],
  independent_153_degree4_rule_all_directed_raw_intervals_overlap=True,isolated_real_tag_agrees_with_prior_129_rule=True,
  fixed_other_components_and_orbit_uncomputed=True),indent=2))
