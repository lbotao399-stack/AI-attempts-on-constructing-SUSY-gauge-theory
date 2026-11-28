from pathlib import Path
from fractions import Fraction as Q
from hashlib import sha256
from math import prod,factorial,isqrt,comb
from functools import lru_cache
import csv,json
def add(a,b):return a[0]+b[0],a[1]+b[1]
def mul(a,b):
 t=[p*q for p in a for q in b];return min(t),max(t)
def sc(a,q):return mul(a,(q,q))
def sub(a,b):return add(a,sc(b,-1))
def div(a,b):
 assert b[0]>0
 return mul(a,(1/b[1],1/b[0]))
def pa(a,d):return a[0]-d,a[1]+d
Z=(Q(0),)*2
Q0=(Z,Z)
def MA(a,b):return add(a[0],b[0]),add(a[1],b[1])
def MM(a,b):return mul(a[0],b[0]),add(mul(a[1],b[0]),mul(a[0],b[1]))
def MS(a,n):return sc(a[0],n),sc(a[1],n)
def dec(a):
 q=list(map(Q,a));return tuple(pa(tuple(q[j:j+2]),max(map(abs,q[j:j+2]))*Q('1e-20')) for j in (0,2))
def rd(n):return {tuple(map(int,r[:3])):dec(r[3:]) for r in csv.reader(open(f'hinge-close{n}.csv'))}
R,T=rd(125),rd(131)
assert len(R)==len(T)==1730 and R.keys()==T.keys()
assert all(max(a[0],b[0])<=min(a[1],b[1]) for v in R for a,b in zip(R[v],T[v]))
H=[]
for n in (125,131):
 J=json.load(open(f'native48_orbit_shell_sixth_hinge_geom_{n}.json'));H.append(J)
assert all({k:v for k,v in x.items() if k!='input'}=={k:v for k,v in H[0].items() if k!='input'} for x in H)
assert H[0]['hinge']==[2,7,4,4] and H[0]['near_endpoint']==[1,7,4,3] and H[0]['detached_endpoint']==[3,7,4,5]
assert H[0]['pair_fields']==[[1,7,4,4],[2,7,4,5]] and H[0]['direct_h']==4 and H[0]['private_moments']==[[7,1],[7,1]]
Rgeo=json.load(open('native48_orbit_shell_sixth_remainder_geom_125.json'))
assert Rgeo['clean_restricted_pipes'][0][2]==H[0]['near_endpoint']
assert len(Rgeo['actual_independent_26_leftover'])==26 and H[0]['hinge'] not in Rgeo['actual_independent_26_leftover']
assert not ({tuple(q) for q in H[0]['pair_fields']+H[0]['private']} & {tuple(p) for p in Rgeo['physical_new_C1']})
for n,C in [(125,R),(131,T)]:
 assert H[(n-125)//6]['input']==sha256(Path(f'native48_orbit_shell_sixth_hinge_input_{n}.txt').read_bytes()).hexdigest()
 rr=list(csv.reader(open(f'native48_orbit_shell_sixth_hinge_raw_{n}.csv')))[1:4]
 for ell,row in enumerate(rr):
  assert int(row[0])==ell
  deg=24-ell;w=[comb(deg,j)*Q(4,5)**j*Q(1,5)**(deg-j) for j in range(deg+1)]
  a=Q0
  for i in range(deg+1):
   for j in range(deg+1):a=MA(a,MS(C[ell,i,j],w[i]*w[j]*Q(4,5)**(2*ell)/256**2))
  assert all(max(x[0],y[0])<=min(x[1],y[1]) for x,y in zip(a,dec(row[1:])))

near=json.load(open('native48_orbit_shell_sixth_near_exact.json'))
det=json.load(open('native48_orbit_shell_sixth_detpayload_exact.json'))
assert det['actual_contact']==[3,7,4,5] and near['x']==[1,7,4,3]
N=near['bernstein_moments'];D=det['actual_97_dual_endpoint_payloads']
def A(l,i,b):
 v=N[f'{l},{i}'];return tuple(tuple(map(Q,v[q])) for q in (b,b+3))
def B(l,j,b):
 if (l,b) not in {(0,0),(0,2),(1,1),(2,2)}:return Q0
 t={(0,0):0,(1,1):1,(0,2):2,(2,2):3}[l,b]
 return tuple(tuple(map(Q,w)) for w in D[f'{t},{l},{j}'])
results=[[Q0,Q0] for l in range(3)]
for (l,i,j),w in R.items():
 for b in (0,2):
  S=Q0
  for r in ([0] if b==0 else [0,1,2]):
   c=2 if b==2 and r==1 else 1
   S=MA(S,MS(MM(A(l,i,r),B(l,j,b-r)),c))
  results[l][b//2]=MA(results[l][b//2],MS(MM(S,w),2*l+1))
assert results[1][0]==Q0 and results[2]==[Q0,Q0]
Z0,K0=results[0][0]
S0,T0=MA(results[0][1],results[1][1])
# Complete actual hinge replacement polynomial is positive and differentiated;
# per-factor native tails <2e-16 at k=1, including native direct e^4u.
# Liberal bound includes 5 hinge factors, full old physical score and s jets.
assert Q(3**4*4**49,factorial(49))/(1-Q(4,50))<Q('1e-24')
for j in range(2):
 q=25
 assert Q(2*q*64**(q-j),factorial(q-j)*4**q*factorial(q+1))/(1-Q(16,(q+1-j)*(q+2)))<Q('1e-18')
assert Z0[0]>0
Zc,Kc,Sc,Tc=(pa(t,Z0[1]*Q(w)) for t,w in zip((Z0,K0,S0,T0),('1e-12','1e-8','1e-9','1e-5')))
cap=sub(div(Tc,Zc),mul(div(Kc,Zc),div(Sc,Zc)))
# 4+6 physically interacting distal pipes. Independent raw residual derivative
# bounds before subtracting positive separable model scores.
for n in (125,131):
 V=[tuple(map(Q,r[1:4])) for r in csv.reader(open(f'near-tail{n}.csv'))]
 assert V[0][1]<Q('4.100e-8') and V[1][1]<Q('9.48e-10') and V[0][2]<108 and V[1][2]<165
prior=json.load(open('native48_orbit_shell_sixth_near_tail_exact.json'))
e=Q(prior['radial_distortion'][1]);t=Q(prior['angular_tail'][1]);d=(1+e)*(1+t)-1
ra=Q('3.938e-10');rb=Q('4.349e-12')
dr=(Q('4.100e-8')+324*ra+Q('1e-9'))*(1+rb)+(Q('9.48e-10')+495*rb+Q('1e-9'))*(1+ra)
p=Path('native48_orbit_shell_sixth_halves.py').read_text();exec(p[p.index('def bb('):p.index('def angular(')])
a1=bb(1)*improve(1);a2=bb(2)*improve(2)
# l>=3 weighted tail: (3000+20*l)(2*l+1)b_l^10 ratio <1/2.
dt=(1+e)*(3020*3*a1**10+3040*5*a2**10+2*3060*7*bb(3)**10)
b=dr+dt+8000*d
D0=2*d/(1-d);D1=2*b*(1+d)/(1-d)**2
# Near/hinge/detached cap thermal score including center <=5000, native source score M=10.
E=5000;M=10
# Native near <=262 C1 and 69*8 primitive incidences; detached <=36 C1 and 10*8;
# hinge 4 C1 and at most 8 direct. Add exact raw centering.
assert 8*(262+36+4+69+10+1)+168<E
LL=M*M+M;LK=E*LL+2*M*M+M
Zr=pa(Zc,D0*Zc[1]);Kr=pa(Kc,(E*D0+D1)*Zc[1])
Sr=pa(Sc,LL*D0*Zc[1]);Tr=pa(Tc,(LK*D0+LL*D1)*Zc[1])
actual=sub(div(Tr,Zr),mul(div(Kr,Zr),div(Sr,Zr)))
def out(v,n=15):
 k=10**n
 return [str(Q(v[0]*k//1,k)),str(Q(-(-v[1]*k//1),k))]
print('cap',list(map(float,cap)),'actual',list(map(float,actual)),'D0/1',float(D0),float(D1))
print('l1 contrib /Z:',list(map(float,div(results[1][1][0],Zc))), 'raw dk',list(map(float,div(results[1][1][1],Zc))))
assert cap[1]<0 and actual[1]<0
files=['native48_orbit_shell_sixth_near_exact.json','native48_orbit_shell_sixth_detpayload_exact.json','native48_orbit_shell_sixth_hinge_close.cpp','hinge-close125.csv','hinge-close131.csv','native48_orbit_shell_sixth_near_tail_exact.json']
J=dict(scope='80 actual all-e0, actual joint 26 release, fixed remaining 10 right odds, not full native orbit',one_cap_normalized_log_kss=out(cap),actual_normalized_log_kss=out(actual),arithmetic_model_l1_raw_second_over_Z=out(div(results[1][1][0],Zc),25),scaled_raw_kss_over_Z=out(div(Tc,Zc)),cap_exact_zero_odd_jets=True,actual_l2_excluded_by_symmetry=True,centered_k_shift=168,correct_raw_scale='physical = 256^(48+13) * 10^225 * stored contraction; physical k subtracts paired 168',prior_near_scope_erratum='256^226 was a total-factor tally confused with scaled edges; true near scale 256^48*10^225',old_hinge_point_modes_reconstructed_overlap=12,all_3460_common_hinge_coefficient_duals_overlap=True,transport_value_k_ratio_err=[out((D0,D0),24),out((D1,D1),24)],sha256={p:sha256(Path(p).read_bytes()).hexdigest() for p in files})
Path('native48_orbit_shell_sixth_hinge_close_exact.json').write_text(json.dumps(J,indent=2)+'\n')
