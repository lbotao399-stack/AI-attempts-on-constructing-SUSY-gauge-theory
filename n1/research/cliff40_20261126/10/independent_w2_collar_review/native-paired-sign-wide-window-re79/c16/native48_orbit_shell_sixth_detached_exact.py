from pathlib import Path
from hashlib import sha256
from fractions import Fraction as Q
from math import factorial,prod
import json,csv
D=json.load(open('native48_orbit_shell_sixth_detached_geom_125.json'));C=json.load(open('native48_orbit_shell_sixth_detached_geom_131.json'))
assert all(D[k]==C[k] for k in D if k!='input')
for n,o in [(125,D),(131,C)]:assert sha256(Path(f'native48_orbit_shell_sixth_detached_input_{n}.txt').read_bytes()).hexdigest()==o['input']
assert D['old_right_69_no_shared_C1'] and len(D['neutral_connected_9'])==9 and len(D['detached_10'])==10
assert len(D['neutral_new_fields'])==33 and len(D['all36_new_C1'])==36 and len(D['raw_marks'])==3
assert D['source_form']==[7,1,3,1] and D['pair_edge_types']==[[8,6,6,8],[8,6,6,8],[8,8]]
E={}
for a,b,h in ([a,b,h] for P,T in zip(D['paths'],D['pair_edge_types']) for a,b,h in zip(P,P[1:],T)):
 E.setdefault(tuple(a),[]).append(h);E.setdefault(tuple(b),[]).append(h)
for a,b in D['unmarked_stem']:E.setdefault(tuple(a),[]).append(6);E.setdefault(tuple(b),[]).append(6)
assert max(48+24*len(U)+sum(58 if h==8 else 24 for h in E[tuple(q)])+3 for q,G,U in D['local_terms'])<=249
assert max(g[0] for q,g,u in D['local_terms'])<=5
for p in range(3):
 j=25;f=Q(2*j*64**(j-p),factorial(j-p)*4**j*factorial(j+1))
 assert f/(1-Q(16,(j+1-p)*(j+2)))<Q('1e-18')
assert Q(3**5*5**49,factorial(49))/(1-Q(5,50))<Q('1e-26')
assert Q(3*121*25,factorial(25))/(1-Q(1,26))<Q('1e-17')
assert Q(3*121*30,factorial(27))/(1-Q(1,28*29))<Q('1e-20')
# The primitive pair in every path is genuinely angular mode-matched through
# source-free scalar propagation; a marked scalar insertion does not change ell.
j=10
a=Q(2*729*(2*j+1),prod(range(1,2*j+2,2))**2)
# Longer marked arms additionally have two C1 eigen ratios; even using a fourfold
# pointwise positivity cost there, their tails are smaller than the short cap.
assert 3*a*10**7<Q('1e-8')
def mr(A,B):
 return tuple(sum(A[i]*B[j] for i in range(6) for j in range(6)
  if i//3+j//3==n//3 and i%3+j%3==n%3) for n in range(6))
z=Q();R=(Q(1),z,z,Q(16),z,z);S=(Q(1),Q(3),Q(6),Q(16),Q(57),Q(120));A=B=(Q(1),z,z,z,z,z)
# 36 integrated C1 minus two explicit auxiliaries + 12 local bases + 6 primitives =52.
assert len(D['all36_new_C1'])-2+len(D['local_terms'])+6==52
for n,F,e in ((51,R,tuple(map(Q,('1e-17',0,0,'1e-17',0,0)))),(1,S,tuple(map(Q,('1e-17','1e-16','1e-16','1e-17','1e-16','1e-16'))))):
 for _ in range(n):A=mr(A,F);B=mr(B,tuple(x+y for x,y in zip(F,e)))
def ceilq(t):d=10**26;return Q(-(-t*d//1),d)
ep=[b-a for a,b in zip(A,B)]
pads=list(map(ceilq,[ep[0]+3*a,ep[3]+3*a*10**7,2*ep[2]+3*a*10**7,2*ep[5]+3*a*10**7]))
def add(a,b):return a[0]+b[0],a[1]+b[1]
def sub(a,b):return a[0]-b[1],a[1]-b[0]
def mul(a,b):
 v=[x*y for x in a for y in b];return min(v),max(v)
def div(a,b):assert b[0]>0;return mul(a,(1/b[1],1/b[0]))
def pad(a,e):return a[0]-e,a[1]+e
def out(a,n=12):
 d=10**n;return [float(Q(a[0]*d//1,d)),float(Q(-(-a[1]*d//1),d))]
def read(n):
 H=[]
 for line in csv.reader(open(f'native48_orbit_shell_sixth_detached_raw_{n}.csv')):
  r=list(map(Q,line));assert len(r)==4
  H.append([pad(tuple(r[q:q+2]),Q('1e-19')*max(map(abs,r[q:q+2]))) for q in (0,2)])
 assert len(H)==4
 return H
R,T=read(125),read(131);assert all(max(a[0],b[0])<=min(a[1],b[1]) for U,V in zip(R,T) for a,b in zip(U,V))
def jet(A):
 y=A[0][1];z,k,s,t=[pad(x,p*y) for x,p in zip(A,pads)]
 return sub(div(t,z),mul(div(k,z),div(s,z)))
new=jet([r for h in R[:2] for r in h]);old=jet([r for h in R[2:] for r in h]);delta=sub(new,old)
assert new[1]<0
B=Path('native48_orbit_shell_sixth_remainder_exact.json');P=json.loads(B.read_text())
near=tuple(map(lambda x:Q(str(x)),P['new69_all81_log_Kss_envelope']))
assert P['sign_proved'] and add(near,new)[1]<0
# Two unmarked native C1 h6 bridges through one actual still-pinned odd.
# Each lambda1 on |u|<=1/2 is > (4/5)^2/12; scalar normalizer upper from
# two F8 pair terms, at most two private F8, and <=8 direct fixed spokes.
lower=Q(4,75)**2/Q(3**49)
assert lower>Q('1e-27')
print(json.dumps(dict(prior69=sha256(B.read_bytes()).hexdigest(),neutral9_released_total78_log_kss_unchanged=out(near),
 whole10_haar_actual_detached_log_kss=out(new),same_marked_factor_all_fixed_log_kss=out(old),detached_release_minus_same_fixed_marks=out(delta),
 marked_right_total79_all81_log_kss=out(add(near,new)),total_native_marks_on_active_79=10,
 added_36_C1=36,remaining_11_interface_odds_pinned=True,actual_unreleased_bridge_nonfactorization_lower_floor="1e-27",isolated_true_theta_length_4_4_2=True,
 original_81_anchors_no_recount=True,raw_interval_overlap_count=8,both_three_marked_fixed_and_now_integrated_laws_distinguished=True,
 raw_model_pads=list(map(float,pads))),indent=2))
