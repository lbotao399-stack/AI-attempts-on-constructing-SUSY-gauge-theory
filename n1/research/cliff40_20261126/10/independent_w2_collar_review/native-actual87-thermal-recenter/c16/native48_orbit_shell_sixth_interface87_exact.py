from pathlib import Path
from fractions import Fraction as Q
from math import factorial,prod,isqrt
from hashlib import sha256
from functools import lru_cache
import csv,json
from itertools import combinations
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
 a=raw(f'if87-near{r}-{n}.csv',n);b=raw(f'if87-det{r}-{n}.csv',n)
 Z=K=S=T=(Q(0),)*2
 for i in a:
  az,ak,ass,at=a[i];bz,bk,bss,bt=b[i]
  Z=add(Z,mul(az,bz))
  K=add(K,add(mul(ak,bz),mul(az,bk)))
  S=add(S,add(mul(ass,bz),mul(az,bss)))
  T=add(T,add(add(mul(at,bz),mul(ass,bk)),add(mul(ak,bss),mul(az,bt))))
 return Z,K,S,T
def capsule(n):
 vals=[terms(n,r) for r in (11,12,21,22)]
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


oldrank=json.load(open('if86-rank.json'));newrank=json.load(open('if87-rank.json'))
e4,ek4=map(Q,oldrank['rank_history'][1]);e5,ek5=map(Q,newrank['residue_value_k'])
assert e4<Q('1.926e-8') and ek4<Q('4.221e-7') and e5<Q('1.2e-6') and ek5<Q('1.66e-5')
v0=(1+e4)*(1+e5)-1
k0=(ek4+40*e4)*(1+e5)+(ek5+40*e5)*(1+e4)
mask=(4,7,8,4);y1=(3,7,8,5);a1p=(5,7,8,3);q86=(2,7,8,4)
full=Wn|{P,q86,mask};assert len(full)==87 and v['go'][mask]&(full-{mask})=={y1,a1p}
X=set(map(tuple,v['D']['boundary']))|{tuple(q) for q in v['RE']['actual_independent_26_leftover']}
capW=full-X;assert len(capW)==61
Y=set().union(*(v['fin'][q] for q in capW))
aux=v['AUX']|set(map(tuple,v['D']['reintroduced']));assert len(aux)==3 and aux<=Y
Nr=sum(len(set(nb(q))-v['C1'].keys()) for q in capW);assert len(Y)==238 and Nr==182
assert not (v['fin'][mask]&{tuple(q) for q in v['RE']['physical_new_C1']})
assert mm([co(mask,q) for q in set(nb(mask))-v['C1'].keys()])==[2,0,0]
for p,h,end,b in [((4,7,8,5),2,[y1],1),((4,7,9,4),3,[],1),((4,8,8,4),5,[],-1),((5,7,8,4),6,[a1p],1)]:
 a=(set(nb(p))&full)-{mask};assert sorted(a)==end and co(p,mask)==(b,0)
 assert all(co(p,r)==(1,0) for r in a)
 assert mm([co(p,r) for r in set(nb(p))-a-{mask}])==[h,0,0] 
ng={};exec(Path('native48_orbit_shell_sixth_4ax_data.py').read_text().split('n=int(sys.argv')[0],ng)
assert ng['post'][30]==a1p
cyc=ng['C'];i=cyc.index(ng['markRoot']);cyc=cyc[i+1:]+cyc[:i+1]
assert cyc[3]==a1p and cyc[10]==a0
bond=[ng['E'][tuple(sorted((u,v)))][1] for u,v in zip(cyc,cyc[1:]+cyc[:1])]
assert bond[10:]+bond[:3]==[6,8,8,6]
assert bond[3:5]+bond[8:10]==[6,2,2,6]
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

center=Q(4*len(Y)+168);E=Q(4*len(Y)+Nr+8*len(aux));M=Q(10);Smax=M*M+M;Sextra=2*M*M+M
assert center==1120 and E==1158
# Physical F log score in [0,8]. The 182 incident ordinary links and <=24 auxiliary
# restored links are in [-1,1]. Midpoint shift cancels identically in log_kss.
A=A[0],sub(A[1],mul(A[0],(center,center))),A[2],sub(A[3],mul(A[2],(center,center)))
rank=(v0,E*v0+k0,Smax*v0,(E*Smax+Sextra)*v0+Smax*k0)
Z,K,S,T=[pad(t,A[0][1]*(Q(e)+d)) for t,e,d in zip(A,('1e-8','1e-4','1e-6','.01'),rank)]
def jet(x):
 a,b,c,d=x;return sub(div(d,a),mul(div(b,a),div(c,a)))
reference=jet((Z,K,S,T))
a=bb(1)*improve(1);b=bb(2)*improve(2)

def ang(A,B):
 # Power A of refined h6 ratio; power B of universal h2 ratio.
 L=A+B; top=[3*a**A*bb(1)**B,5*b**A*bb(2)**B,14*bb(3)**L]
 return sum(top), L*sum(c*k for c,k in zip(top,(26,28,30)))

U={1:ang(2,0),2:ang(4,0),3:ang(1,1),4:ang(4,0),5:ang(1,1)}
def AD(X,Y):return X[0]+Y[0],X[1]+Y[1]
def MD(X,Y):return X[0]*Y[0],X[0]*Y[1]+X[1]*Y[0]
def pro(xs):
 z=(Q(1),Q(0))
 for x in xs:z=MD(z,x)
 return z
# Physical near A--A1 angular correlation across the two genuine ring paths.
# Short two h6 + two primitive, primitive λ1/λ0 <=1/3, λ_l/λ0 <=2/(2l+1)!!.
short=3*a**2/9+5*b**2*Q(2,15)**2+14*bb(3)**2*Q(2,105)**2
long=ang(2,2)[0] # two h6 + two h2, omit weakening from modified positive parallel section
xi=short+long+short*long
cal=xi/(1-xi)
assert cal<Q('.0032')
pairs={(1,2):ang(6,0),(1,3):ang(5,1),(1,4):ang(8,0),(1,5):ang(5,1),
       (2,3):ang(7,1),(2,4):ang(10,0),(2,5):ang(7,1),
       (3,4):ang(5,1),(3,5):MD(ang(2,2),(cal,2000*cal)),(4,5):ang(5,1)}
tt=(Q(0),Q(0));ss=(Q(0),Q(0))
for r in range(2,6):
 for p in combinations(U,r):
  ss=AD(ss,pro(U[i] for i in p))
  if r==2:bound=pairs[p]
  else:
   # Exactly one source-free coupling incident at x: integrate its orientation
   # over the actual two h6 clean links once before applying sup bound.
   x=set(p)&{1,2}
   bound=pro(ang(4 if i==1 else 6,0) if len(x)==1 and i in x else U[i] for i in p)
  tt=AD(tt,bound)
t,tk=tt
m=(2*a**3+a);h=m*a**2;f=Q(1,6)
u=2*f*(h*(a**2+a**4)+m*(2*a*bb(1)+a**4))/3
uk=2*f*(h*(52*a**2+104*a**4)+m*(104*a*bb(1)+104*a**4))/3
g=u+2*m*f*ss[0];gk=uk+2*m*f*ss[1]
assert t<Q('1.42e-5') and g<Q('.0005')
err=(t,E*t+tk,Smax*t+g,(E*Smax+Sextra)*t+Smax*tk+(E+500)*g+gk)
cap=tuple(pad(q,e*Z[1]) for q,e in zip((Z,K,S,T),err))
J=jet(cap)
print('reference',list(map(float,reference)),'cap87',list(map(float,J)),'angular error raw',list(map(float,err)))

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
print('actual87 via 26 native distal',list(map(float,Y)))
files=['if86-rank.json','if87-rank.json','if86-shell125.csv','if86-shell131.csv','native48_orbit_shell_sixth_interface87_near.cpp','native48_orbit_shell_sixth_interface87_det.cpp','if86-joined.json']+[f'if87-{p}{r}-{n}.csv' for p in ('near','det') for r in (11,12,21,22) for n in (125,131)]
d=dict(scope='actual full originally coupled 87 restricted right law at all +e0 external separator, three other right odds still pinned',base_scalar_reference=out(reference),cap_fully_angular=out(J),actual_log_kss=out(Y),all_4_independent_raw_jet_intervals_overlap=True,angular_raw_upper=[out((x,x)) for x in err],angular_equal_mode_tail=out((t,t)),near_dipole_bound=out((h,h)),five_hinge_cross_source_bound=out((g,g)),source_has_single_factor=True,native_4_plus_4_shell_value_k=[out((d0,d0)),out((d1,d1))],actual_rank2_products_relative_residual=[out((v0,v0)),out((k0,k0))],physical_raw_multiplier='256^61 (no extra 10^225 for node-based closure)',raw_k_center=168,additional_constant_k_center=1120,centered_score_envelope=1158,native_A_A1_angular_correlation_cap=out((cal,cal)),source_hashes={p:sha256(Path(p).read_bytes()).hexdigest() for p in files})
Path('if87-joined.json').write_text(json.dumps(d,indent=2)+'\n')
