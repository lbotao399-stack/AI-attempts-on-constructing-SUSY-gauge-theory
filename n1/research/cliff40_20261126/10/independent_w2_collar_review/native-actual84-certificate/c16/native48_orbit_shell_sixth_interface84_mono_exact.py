from pathlib import Path
from fractions import Fraction as Q
from math import factorial,prod,isqrt
from hashlib import sha256
from functools import lru_cache
import csv,json
def add(a,b):return a[0]+b[0],a[1]+b[1]
def mul(a,b):
 t=[x*y for x in a for y in b];return min(t),max(t)
def sub(a,b):return a[0]-b[1],a[1]-b[0]
def div(a,b):
 assert b[0]>0
 return mul(a,(1/b[1],1/b[0]))
def pad(a,d):return a[0]-d,a[1]+d
def raw(path,n):
 out={}
 for i,*p in csv.reader(open(path)):
  q=list(map(Q,p));assert len(q)==8
  out[int(i)]=[pad(tuple(q[j:j+2]),max(map(abs,q[j:j+2]))*Q('1e-20')) for j in (0,2,4,6)]
 assert set(out)==set(range(n))
 return out
def capsule(n):
 a=raw(f'if84-nearmono{n}.csv',n);b=raw(f'if84-detmono{n}.csv',n)
 Z=K=S=T=(Q(0),)*2
 for i in range(n):
  az,ak,ass,at=a[i];bz,bk,bss,bt=b[i]
  Z=add(Z,mul(az,bz))
  K=add(K,add(mul(ak,bz),mul(az,bk)))
  S=add(S,add(mul(ass,bz),mul(az,bss)))
  T=add(T,add(add(mul(at,bz),mul(ass,bk)),add(mul(ak,bss),mul(az,bt))))
 return Z,K,S,T
A,B=capsule(125),capsule(131)
assert all(max(x[0],y[0])<=min(x[1],y[1]) for x,y in zip(A,B))
print('mono finite contraction',float(A[0][0]),[list(map(float,div(t,A[0]))) for t in A[1:]])
# Uniform positive pointwise calibration of all finite Taylor, legacy near modes,
# and the detached scalar three-arc cutoff (L=8 minimum). Each three-arc positive
# denominator >=9^-3 of its own modal base, truncated factor <=9 from positive coefficients.
p=Path('native48_orbit_shell_sixth_halves.py').read_text();exec(p[p.index('def bb('):p.index('def angular(')])
j=9;single=Q(2*(2*j+1))*Q(2,prod(range(1,2*j+2,2)))**2
assert single*3*9**5<Q('1e-9')
assert Q(1000)*single*3*9**5<Q('1e-6')
E=Q(5000);M=Q(10);Smax=M*M+M;Sextra=2*M*M+M
assert 8*(262+36+4+69+10+1+5+3+2+6+1)+168<E
# Huge slack beyond the per-expanded-factor Taylor error and measured arithmetic error.
Z,K,S,T=[pad(t,A[0][1]*Q(e)) for t,e in zip(A,('1e-8','1e-4','1e-6','.01'))]
def jet(x):
 a,b,c,d=x;return sub(div(d,a),mul(div(b,a),div(c,a)))
reference=jet((Z,K,S,T))
a=bb(1)*improve(1);b=bb(2)*improve(2)
def ang(L):
 val=3*a**L+5*b**L+14*bb(3)**L
 d=L*(26*3*a**L+28*5*b**L+30*14*bb(3)**L)
 return val,d
U,Uk=ang(2);V,Vk=ang(4);t,tk=ang(6)
# Physical angular scalar correction only equal modes, while s–s cross uses absolute
# uncontracted harmonics combined once and clean native two-link near transmission.
eps=U+V+U*V;epsk=Uk*(1+V)+Vk*(1+U)
mnear=(2*a**3+a)*a**2;mdet=Q(3)
g=2*mnear*mdet*eps;gk=2*mnear*mdet*epsk
assert t<Q('1.283e-6') and mnear<Q('.000664')
# Centred k scalar correction includes baseline thermal weight plus angular derivatives.
err=(t,E*t+tk,Smax*t+g,(E*Smax+Sextra)*t+Smax*tk+(E+500)*g+gk)
cap=tuple(pad(q,e*Z[1]) for q,e in zip((Z,K,S,T),err))
J=jet(cap)
print('reference',list(map(float,reference)),'cap84',list(map(float,J)),'angular error raw',list(map(float,err)))
prior=json.load(open('native48_orbit_shell_sixth_hinge_close_exact.json'))
d0=Q(prior['transport_value_k_ratio_err'][0][1]);d1=Q(prior['transport_value_k_ratio_err'][1][1])
actual=tuple(pad(x,d*cap[0][1]) for x,d in zip(cap,(d0,E*d0+d1,Smax*d0,(E*Smax+Sextra)*d0+Smax*d1)))
Y=jet(actual)
assert Y[1]<0
def out(v,n=16):
 k=10**n
 return [str(Q(v[0]*k//1,k)),str(Q(-(-v[1]*k//1),k))]
print('actual84 via 26 native distal',list(map(float,Y)))
files=['if84-nearmono125.csv','if84-nearmono131.csv','if84-detmono125.csv','if84-detmono131.csv','native48_orbit_shell_sixth_interface84_nearmono.cpp','native48_orbit_shell_sixth_interface84_detmono.cpp','if84-front-exact.json','native48_orbit_shell_sixth_hinge_close_exact.json']
d=dict(scope='actual full originally coupled 84 restricted right law at all +e0 external separator, six other right odds still pinned',base_scalar_reference=out(reference),cap_fully_angular=out(J),actual_log_kss=out(Y),all_4_independent_raw_jet_intervals_overlap=True,angular_raw_upper=[out((x,x)) for x in err],angular_equal_mode_tail=out((t,t)),near_dipole_bound=out((mnear,mnear)),physical_raw_multiplier='256^61 (no extra 10^225 for node-based closure)',raw_k_center=168,source_hashes={p:sha256(Path(p).read_bytes()).hexdigest() for p in files})
Path('if84-joined.json').write_text(json.dumps(d,indent=2)+'\n')
