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
 a=raw(f'if88-near{r}-{n}.csv',n);b=raw(f'if88-det{r}-{n}.csv',n)
 Z=K=S=T=(Q(0),)*2
 for i in a:
  az,ak,ass,at=a[i];bz,bk,bss,bt=b[i]
  Z=add(Z,mul(az,bz))
  K=add(K,add(mul(ak,bz),mul(az,bk)))
  S=add(S,add(mul(ass,bz),mul(az,bss)))
  T=add(T,add(add(mul(at,bz),mul(ass,bk)),add(mul(ak,bss),mul(az,bt))))
 return Z,K,S,T
def capsule(n):
 vals=[terms(n,r) for r in (111,112,121,122,211,212,221,222)]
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



oldrank=json.load(open('if86-rank.json'));newrank=json.load(open('if87-rank.json'));r88=json.load(open('if88-rank.json'))
e4,ek4=map(Q,oldrank['rank_history'][1]);e5,ek5=map(Q,newrank['residue_value_k']);e6,ek6=map(Q,r88['residue_value_k'])
assert e4<Q('1.926e-8') and ek4<Q('4.221e-7') and e5<Q('1.2e-6') and ek5<Q('1.66e-5') and e6<Q('9.231e-7') and ek6<Q('1.110e-5')
errs=[(e4,ek4),(e5,ek5),(e6,ek6)]
v0=prod(1+e for e,k in errs)-1
k0=sum((k+40*e)*prod(1+b[0] for j,b in enumerate(errs) if i!=j) for i,(e,k) in enumerate(errs))
q87=(4,7,8,4);q86=(2,7,8,4);fresh=(4,7,6,4)
z=(5,7,6,3);c=(3,7,6,5)
full=Wn|{P,q86,q87,fresh};assert len(full)==88 and v['go'][fresh]&(full-{fresh})=={z,c}
X=set(map(tuple,v['D']['boundary']))|{tuple(q) for q in v['RE']['actual_independent_26_leftover']}
capW=full-X;assert len(capW)==62
Y=set().union(*(v['fin'][q] for q in capW))
aux=v['AUX']|set(map(tuple,v['D']['reintroduced']));assert len(aux)==3 and aux<=Y
Nr=sum(len(set(nb(q))-v['C1'].keys()) for q in capW);assert len(Y)==239 and Nr==187
assert not (v['fin'][fresh]&{tuple(q) for q in v['RE']['physical_new_C1']})
assert mm([co(fresh,q) for q in set(nb(fresh))-v['C1'].keys()])==[3,0,0]
for p,h,end,bx in [((4,7,6,5),2,[c],1),((4,8,6,4),5,[],-1),((5,7,6,4),6,[z],1)]:
 aa=(set(nb(p))&full)-{fresh};assert sorted(aa)==end and co(p,fresh)==(bx,0)
 assert all(co(p,r)==(1,0) for r in aa)
 assert mm([co(p,r) for r in set(nb(p))-aa-{fresh}])==[h,0,0]
ng={};exec(Path('native48_orbit_shell_sixth_4ax_data.py').read_text().split('n=int(sys.argv')[0],ng)
assert ng['post'][23]==z
cyc=ng['C'];i=cyc.index(ng['markRoot']);cyc=cyc[i+1:]+cyc[:i+1]
center_node=(5,8,6,3)
assert cyc[1]==center_node and cyc[10]==a0
assert ng['E'][tuple(sorted((z,center_node)))][1]==8
bond=[ng['E'][tuple(sorted((u,w)))][1] for u,w in zip(cyc,cyc[1:]+cyc[:1])]
assert bond[10:]+bond[:3]==[6,8,8,6] and bond[3:5]+bond[8:10]==[6,2,2,6]
source=sorted((q,ng['G'][q],[(h,d,e,b) for h,d,e,b in ng['U'][q] if d]) for q,k in ng['mts'].items() if k)
assert [a[1][1:] for a in source]==[[2,2],[1,1]]
assert [a[2] for a in source]==[[(7,-1,3,1)],[(7,-1,1,1)]]
assert v['source_form']==(7,1,3,1) or v['source_form']==[7,1,3,1]
# positive real field Haar derivative controls at sqrt(g)>=6, checked in rationals
R=Q(1,12);R1=Q(13,864);R2=Q('.0042')
assert (Q(1,6**3)+Q(3,6**4)+Q(3,6**5))/8<Q('.001')
assert Q('.001')+3*Q(7,864)*R+2*R**3<R2
L1=Q(7,2);L2=3+106*R+12*R1
DL1=3+6*(2*R+128*R1)
DL2=3+106*(2*R+128*R1)+12*(4*R1+128*R2)
assert L1**2+L2<25 and 2*L1*DL1+DL2<400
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

center=Q(4*len(Y)+168);E=Q(4*len(Y)+Nr+8*len(aux));Smax=Q(25);Sextra=Q(400)
assert center==1124 and E==1167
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

# sixth coupler: h6,h2,primitive; its leaf is integrated into auxiliary B.
p1,p2,p3=Q(1,3),Q(2,15),Q(2,105)
a3=bb(3);b1,b2,b3=bb(1),bb(2),bb(3)
modes=[(a,b1,p1),(b,b2,p2),(a3,b3,p3)]
def ap(A,B,Pn,extra=0):
 z=[3*modes[0][0]**A*modes[0][1]**B*modes[0][2]**Pn,
    5*modes[1][0]**A*modes[1][1]**B*modes[1][2]**Pn,
    14*modes[2][0]**A*modes[2][1]**B*modes[2][2]**Pn]
 return sum(z),sum(z[j]*( (A+B)*(26+2*j)+Pn*(5+j)+extra) for j in range(3))
U[6]=ap(1,1,1)
# Exact native A--B and A1--B short and long paths. Long A--A1 has two h6
# and two h2 plus positive middle arc with thermal cap96, then short arm to B.
Sp,Lp=ap(1,0,1),ap(3,2,1,96);C=MD(Sp,Lp)
Vv=ap(2,2,1)
N=AD(AD(ap(3,2,2),ap(5,4,2,96)),MD(Vv,C))
A_B=(N[0]/(1-C[0]),N[1]/(1-C[0])+N[0]*C[1]/(1-C[0])**2)
assert A_B[0]<Q('6.1e-6')
pairs.update({(1,6):ap(5,1,1),(2,6):ap(7,1,1),(3,6):A_B,(4,6):ap(5,1,1),(5,6):A_B})
# Triple (3,5,6): independent arms only conditional on common B with the long
# closing A--A1 temporarily monopolar, then restore its pointwise correction.
Llong=(long,500*long)
er=(2*long/(1-long),2*Llong[1]*(1+long)/(1-long)**2)
inner=AD(MD(MD(ap(2,1,1),ap(2,1,1)),U[6]), MD(MD(MD(U[3],U[5]),U[6]),er))
tt=(Q(0),Q(0));ss=(Q(0),Q(0))
for r in range(2,7):
 for p in combinations(U,r):
  ss=AD(ss,pro(U[i] for i in p))
  if r==2:bound=pairs[p]
  elif p==(3,5,6):bound=inner
  else:
   x=set(p)&{1,2}
   bound=pro(ang(4 if i==1 else 6,0) if len(x)==1 and i in x else U[i] for i in p)
  tt=AD(tt,bound)
t,tk=tt
m=(2*a**3+a);h=m*a**2;f=Q(1,6)
u=2*f*(h*(a**2+a**4)+m*(2*a*b1+a**4+a*b1*p1))/3
uk=2*f*(h*(52*a**2+104*a**4)+m*(104*a*b1+104*a**4+57*a*b1*p1))/3
g=u+2*m*f*ss[0];gk=uk+2*m*f*ss[1]
assert t<Q('3.0e-5') and g<Q('.0006')
err=(t,E*t+tk,Smax*t+g,(E*Smax+Sextra)*t+Smax*tk+(E+500)*g+gk)
cap=tuple(pad(q,e*Z[1]) for q,e in zip((Z,K,S,T),err))
J=jet(cap)
print('reference',list(map(float,reference)),'cap88',list(map(float,J)),'angular error raw',list(map(float,err)))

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
print('actual88 via 26 native distal',list(map(float,Y)))
files=['if88-hinge125.csv','if88-hinge131.csv','if88_rank.py','make_if88.py','native48_orbit_shell_sixth_interface88_hinge.cpp','if86-rank.json','if87-rank.json','if88-rank.json','if86-shell125.csv','if86-shell131.csv','native48_orbit_shell_sixth_interface88_near.cpp','native48_orbit_shell_sixth_interface88_det.cpp','if87-joined.json']+[f'if88-{p}{r}-{n}.csv' for p in ('near','det') for r in (111,112,121,122,211,212,221,222) for n in (125,131)]
files += [f'if{a}-rank-{b}-{c}.txt' for a in (86,87,88) for b in (1,2) for c in ('near','det')]
d=dict(evaluation_k=1,scope='actual full originally coupled 88 restricted right law at all +e0 external separator, two other right odds still pinned',base_scalar_reference=out(reference),cap_fully_angular=out(J),actual_log_kss=out(Y),all_4_independent_raw_jet_intervals_overlap=True,angular_raw_upper=[out((x,x)) for x in err],angular_equal_mode_tail=out((t,t)),near_dipole_bound=out((h,h)),six_hinge_cross_source_bound=out((g,g)),source_has_single_factor=True,native_4_plus_4_shell_value_k=[out((d0,d0)),out((d1,d1))],actual_rank2_products_relative_residual=[out((v0,v0)),out((k0,k0))],physical_raw_multiplier='256^61 (no extra 10^225 for node-based closure)',raw_k_center=168,additional_constant_k_center=1124,centered_score_envelope=1167,physical_raw_source_second_cap=25,physical_raw_source_second_k_intrinsic_cap=400,AB_special_pair_value_k=[out((z,z)) for z in A_B],native_A_A1_angular_correlation_cap=out((cal,cal)),source_hashes={p:sha256(Path(p).read_bytes()).hexdigest() for p in files})
Path('if88-joined.json').write_text(json.dumps(d,indent=2)+'\n')
