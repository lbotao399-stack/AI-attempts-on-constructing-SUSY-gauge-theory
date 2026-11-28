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
 for i,j,*p in csv.reader(open(path)):
  q=list(map(Q,p));assert len(q)==8
  out[(int(i),int(j))]=[pad(tuple(q[h:h+2]),max(map(abs,q[h:h+2]))*Q('1e-20')) for h in (0,2,4,6)]
 assert set(out)=={(i,j) for i in range(n) for j in range(n)}
 return out

def terms(n,r):
 a=raw(f'if86-near{r}-{n}.csv',n);b=raw(f'if86-det{r}-{n}.csv',n)
 Z=K=S=T=(Q(0),)*2
 for i in a:
  az,ak,ass,at=a[i];bz,bk,bss,bt=b[i]
  Z=add(Z,mul(az,bz))
  K=add(K,add(mul(ak,bz),mul(az,bk)))
  S=add(S,add(mul(ass,bz),mul(az,bss)))
  T=add(T,add(add(mul(at,bz),mul(ass,bk)),add(mul(ak,bss),mul(az,bt))))
 return Z,K,S,T
def capsule(n):
 vals=[terms(n,r) for r in (1,2,3)]
 return tuple((sum(x[0] for x in z),sum(x[1] for x in z)) for z in zip(*vals))
v={};exec(Path('native48_orbit_shell_sixth_detached_data.py').read_text().split('n=int(sys.argv')[0],v)
P=(4,7,4,4); x=(1,7,4,3);y=(3,7,4,5);a0=(5,7,4,3);q=(1,6,5,3)
Wn=(v['X']|v['Q']|{v['bridge'],q,(4,7,6,2),(3,8,5,1),(3,8,7,1)})-set(map(tuple,v['D']['boundary']))
assert len(Wn)==84 and P in v['remaining']-Wn and len(Wn|{P})==85
assert v['go'][P]&Wn=={y,a0}
F=v['fin'][P];assert len(F)==4 and not (F&v['fin'][q])
assert not (F&v['fin'][v['bridge']])
assert not (F&{tuple(y) for y in v['RE']['physical_new_C1']})
co=v['co'];mm=v['mm'];nb=v['neighbors']
for p,h,target,sg in [((4,7,4,5),2,[y],1),((5,7,4,4),6,[a0],1),((4,7,3,4),3,[],1),((4,8,4,4),5,[],-1)]:
 a=set(nb(p))&Wn;assert sorted(a)==target and co(p,P)==(sg,0)
 assert all(co(p,z)==(1,0) for z in target)
 assert mm([co(p,z) for z in set(nb(p))-a-{P}])==[h,0,0]
assert mm([co(P,z) for z in set(nb(P))-v['C1'].keys()])==[2,0,0]

base=json.load(open('if86-rank.json'));assert base['rank']==3
v0,k0=map(Q,base['residue_value_k']);assert v0<Q('1e-12') and k0<Q('3e-11')
# Using physical pivot factors where each component may have sign is linear.
# Directed local coefficient residual relative to positive true combined monopole.
assert Q(5000*110+210)*v0+110*k0<Q('1e-6')
ge=json.load(open('native48_orbit_shell_sixth_remainder_geom_125.json'))
assert ge['clean_restricted_pipes'][0][2]==[1,7,4,3] and ge['clean_restricted_pipes'][1][2]==[1,7,8,3]
for n in (125,131):
 d=Path(f'native48_orbit_shell_sixth_remainder_input_{n}.txt').read_text().splitlines()
 g=Path(f'if86-shell-{n}.txt').read_text().splitlines()
 assert len(d)==n+11 and len(g)==n+7 and g==d[:n+1]+d[n+3:n+6]+d[n+8:]
 rows=list(csv.reader(open(f'if86-shell{n}.csv')))
 assert len(rows)==2
 for r in rows:
  v,k,c=map(Q,r[1:4]);assert v<Q('3.918e-10') and k<Q('4.100e-8') and c<108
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
assert 8*(262+36+4+69+10+1+5+3+2+6+1+4+1)+168<E
# Huge slack beyond the per-expanded-factor Taylor error and measured arithmetic error.
Z,K,S,T=[pad(t,A[0][1]*Q(e)) for t,e in zip(A,('1e-8','1e-4','1e-6','.01'))]
def jet(x):
 a,b,c,d=x;return sub(div(d,a),mul(div(b,a),div(c,a)))
reference=jet((Z,K,S,T))
a=bb(1)*improve(1);b=bb(2)*improve(2)

def ang(A,B):
 # Power A of refined h6 ratio; power B of universal h2 ratio.
 L=A+B; top=[3*a**A*bb(1)**B,5*b**A*bb(2)**B,14*bb(3)**L]
 return sum(top), L*sum(c*k for c,k in zip(top,(26,28,30)))
U1=ang(2,0);U2=ang(4,0);U3=ang(1,1);U4=ang(4,0)
def AD(X,Y):return X[0]+Y[0],X[1]+Y[1]
def MD(X,Y):return X[0]*Y[0],X[0]*Y[1]+X[1]*Y[0]
tri=MD(MD(U1,U2),U3)
# scalar surviving pairs; (1,3),(2,3) must pass near two clean links x->A2.
t,tk=AD(AD(AD(ang(6,0),ang(5,1)),ang(7,1)),tri)

oldmulti=AD(AD(AD(MD(U1,U2),MD(U1,U3)),MD(U2,U3)),tri)
for pair in (ang(8,0),ang(10,0),ang(5,1),MD(U4,oldmulti)):
 t,tk=AD((t,tk),pair)
assert t<Q('6.6e-6')
m=(2*a**3+a);h=m*a**2; f=Q(1,6)
# actual near source µ through marked branch, h two clean contact links; detached
# first mark has exact local |2 F'/F|<=1/6. Singleton vector projection 1/3.
u=2*f*(h*(a**2+a**4)+m*(a*bb(1)+a**4))/3
uk=2*f*(h*(52*a**2+104*a**4)+m*(52*a*bb(1)+104*a**4))/3
X=AD(AD(AD(MD(U1,U2),MD(U1,U3)),MD(U2,U3)),tri)

X=AD(X,MD(U4,AD(oldmulti,AD(U1,AD(U2,U3)))))
g=u+2*m*f*X[0];gk=uk+2*m*f*X[1]
assert h<Q('.000664') and m<Q('.088104') and g<Q('.000174')
# 500 reserve covers derivative of transmitted source amplitudes; tightened
# detached weight is a single source F7 with score derivative at k=1 < 30f.
err=(t,E*t+tk,Smax*t+g,(E*Smax+Sextra)*t+Smax*tk+(E+500)*g+gk)
cap=tuple(pad(q,e*Z[1]) for q,e in zip((Z,K,S,T),err))
J=jet(cap)
print('reference',list(map(float,reference)),'cap86',list(map(float,J)),'angular error raw',list(map(float,err)))

# Original 26 jointly integrated, but both A2/A3 pipes are now intercepted
# at depth2. Correct exact pair is 4+4, not the earlier 4+6 envelope.
ra=Q('3.938e-10');e=(1+ra)**2-1
ts=ang(8,0)[0]
ds=(1+e)*(1+ts)-1
dr=2*(Q('4.100e-8')+324*ra+Q('1e-9'))*(1+ra)
dta=(1+e)*(3020*3*a**8+3040*5*b**8+2*3060*7*bb(3)**8)
bs=dr+dta+8000*ds
d0=2*ds/(1-ds);d1=2*bs*(1+ds)/(1-ds)**2
print('actual 4+4 shell transport',float(d0),float(d1))
actual=tuple(pad(x,d*cap[0][1]) for x,d in zip(cap,(d0,E*d0+d1,Smax*d0,(E*Smax+Sextra)*d0+Smax*d1)))
Y=jet(actual)
assert Y[1]<0
def out(v,n=16):
 k=10**n
 return [str(Q(v[0]*k//1,k)),str(Q(-(-v[1]*k//1),k))]
print('actual86 via 26 native distal',list(map(float,Y)))
files=['if86-rank.json','if86-shell125.csv','if86-shell131.csv','native48_orbit_shell_sixth_interface86_near.cpp','native48_orbit_shell_sixth_interface86_det.cpp','if85-joined.json']+[f'if86-{p}{r}-{n}.csv' for p in ('near','det') for r in (1,2,3) for n in (125,131)]
d=dict(scope='actual full originally coupled 86 restricted right law at all +e0 external separator, four other right odds still pinned',base_scalar_reference=out(reference),cap_fully_angular=out(J),actual_log_kss=out(Y),all_4_independent_raw_jet_intervals_overlap=True,angular_raw_upper=[out((x,x)) for x in err],angular_equal_mode_tail=out((t,t)),near_dipole_bound=out((h,h)),four_hinge_cross_source_bound=out((g,g)),source_has_single_factor=True,native_4_plus_4_shell_value_k=[out((d0,d0)),out((d1,d1))],actual_rank3_relative_residual=[out((v0,v0)),out((k0,k0))],physical_raw_multiplier='256^61 (no extra 10^225 for node-based closure)',raw_k_center=168,source_hashes={p:sha256(Path(p).read_bytes()).hexdigest() for p in files})
Path('if86-joined.json').write_text(json.dumps(d,indent=2)+'\n')
