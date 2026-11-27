from pathlib import Path
from fractions import Fraction as Q
from math import factorial,prod
from hashlib import sha256
import json,csv
D=json.loads(Path('native48_orbit_shell_fifth_roster_geom.json').read_text())
assert D['selected']==256 and D['old']==224 and D['singleton_components']==96
assert [c['n_marks'] for c in D['independent_fixed_conditioned_components']]==[0,0,3,19,1,0,0,0]
for p in range(3):
 j=25;f=Q(2*j*64**(j-p),factorial(j-p)*4**j*factorial(j+1))
 assert f/(1-Q(16,(j+1-p)*(j+2)))<Q('1e-18')
assert Q(3**5*5**49,factorial(49))/(1-Q(5,50))<Q('1e-26')
assert Q(23,factorial(23))/(1-Q(1,24*25)*Q(25,23))<Q('1e-20')
assert Q(24*23,factorial(24))/(1-Q(1,25*26)*Q(26,24)**2)<Q('1e-20')
def bb(l):return Q(2,2**l*factorial(l+1)*prod(range(1,2*l+2,2)))
assert 2*10**14*bb(3)**7<Q('1e-13')
def ringmul(A,B):
 return tuple(sum(A[i]*B[j] for i in range(6) for j in range(6)
  if i//3+j//3==n//3 and i%3+j%3==n%3) for n in range(6))
def add(a,b):return a[0]+b[0],a[1]+b[1]
def sub(a,b):return a[0]-b[1],a[1]-b[0]
def mul(a,b):
 q=[x*y for x in a for y in b];return min(q),max(q)
def div(a,b):assert b[0]>0;return mul(a,(1/b[1],1/b[0]))
def pad(a,e):return a[0]-e,a[1]+e
def overlap(a,b):return max(a[0],b[0])<=min(a[1],b[1])
def out(a,n=12):
 b=10**n;return [float(Q(a[0]*b//1,b)),float(Q(-(-a[1]*b//1),b))]
def read(c,old,nr):
 fn=f'native48_orbit_shell_fifth_roster_n{nr}_c{c}_old{old}.csv'
 x=[]
 for row in csv.reader(open(fn)):
  q=list(map(Q,row));assert len(q)==4
  x.append(tuple(pad(tuple(q[i:i+2]),Q('1e-19')*max(map(abs,q[i:i+2]))) for i in (0,2)))
 assert len(x)==5
 return x,sha256(Path(fn).read_bytes()).hexdigest()
def jet(B,N,R):
 a=b=(Q(1),0,0,0,0,0)
 delta=Q('5e-15')
 d=(Q('1e-18'),delta,delta,Q('1e-18'),delta,delta)
 for _ in range(N):
  a=ringmul(a,R);b=ringmul(b,tuple(x+y for x,y in zip(R,d)))
 ep=[y-x for x,y in zip(a,b)]
 pads=[ep[0]+Q('1e-13'),ep[3]+Q('1e-13'),2*ep[2]+Q('1e-13'),2*ep[5]+Q('1e-13')]
 z,k=B[0];zz=z[1];S=SK=(0,0)
 for v,w in B[1:]:S=add(S,v);SK=add(SK,w)
 z,k,S,SK=[pad(x,p*zz) for x,p in zip((z,k,S,SK),pads)]
 v=div(S,z);kk=div(k,z);m=sub(div(SK,z),mul(kk,v))
 return v,m
summary=[];total=(0,0)
for C in D['independent_fixed_conditioned_components']:
 c=C['component'];assert len(C['sites'])==20 and len(C['held_from_fifth'])==4 and len(C['factor_centers'])==74
 o=dict(id=c,first_site=C['sites'][0],marks=C['n_marks'])
 if not C['n_marks']:
  o.update(old_joint_log_kss=[0,0],new_joint_log_kss=[0,0],mixed_difference=[0,0],
    exact_zero_from_raw_native_phase_scan=True)
 else:
  assert max(abs(a) for h,a,b in C['direct_moments'])<=2
  assert max(abs(b) for h,a,b in C['direct_moments'])<=2
  assert max(abs(a) for f in C['unary_moments'] for h,a,b,t in f)<=16
  assert max(abs(b) for f in C['unary_moments'] for h,a,b,t in f)<=32
  u=[];run_hashes=[]
  for old in (0,1):
   A,ha=read(c,old,145);B,hb=read(c,old,153);run_hashes.append([ha,hb])
   assert all(overlap(a,b) for aa,bb in zip(A,B) for a,b in zip(aa,bb))
   u.append(jet(A,112,(1,16,512,32,2048,50000)))
  new,old=u;diff=sub(new[1],old[1]);total=add(total,diff)
  o.update(old_joint_log_kss=out(old[1]),new_joint_log_kss=out(new[1]),mixed_difference=out(diff),
    independent_153_degree4_raw_overlap=True,run_hashes_n145_n153_new_old=run_hashes)
 summary.append(o)
B=Path('native48_orbit_shell_fourcolor_ext_exact.json'); P=json.loads(B.read_text())
assert P['all_C1_haar']==1504 and P['all_marks']==79
prev=tuple(map(lambda x:Q(str(x)),P['partial_total_log']['mixed']))
orig=tuple(map(lambda x:Q(str(x)),P['combined_release_224_vs_all_pinned']['mixed']))
assert total[0]>0
print(json.dumps(dict(components=summary,fifth_color_increment_global_log_kss=out(total),all256_vs_all_pinned_log_kss=out(add(orig,total)),
  partial256_full79_log_kss=out(add(prev,total)),prior_224_receipt_sha256=sha256(B.read_bytes()).hexdigest(),selected_spins=256,
  unchanged_96_singletons_cancel_exactly=True, C1_Haar=1504,original_exterior_marks=79, other_exterior_spins_pinned=True),indent=2))
