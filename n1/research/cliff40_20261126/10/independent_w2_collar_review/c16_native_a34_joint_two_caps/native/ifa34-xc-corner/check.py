from pathlib import Path
from hashlib import sha256
from fractions import Fraction as Q
from math import factorial
import json
native=Path('ifnative-a34/check.py');s=native.read_text()
exec(s[:s.index('# Load only')])
from fractions import Fraction as Q
from math import factorial as f
gp=Path('ifnative-g7-sharp/receipt.json');lp=Path('ifa34-core-source-leaf/receipt.json')
G=json.loads(gp.read_text());L=json.loads(lp.read_text())
xx=(5,3,6,3);cc=(7,3,6,5);yy=(6,3,6,4)
p7={q for q in peeled if adj[q]&mid}
Gf={f for f,T in facA.items()if T&(mid|p7)}
Yf={f for f,T in facA.items()if yy in T}
XC={f for f,T in facA.items()if T&{xx,cc}}
rem=XC-Gf-Yf;Jf=Gf|Yf|XC
assert [len(z)for z in [Gf,Yf,rem,Jf]]==[90,8,13,111]
assert not(Gf&Yf)
prims=set()
for f0,t in sorted(Jf):
 if f0=='bond':prims.add(t)
 else:prims|={tuple(sorted((t,q)))for q in nb(t)}
assert len(prims)==489
marks=[e for e in prims if co(*e)[1]]
assert len(marks)==1 and not(set(marks[0])&{xx,cc})
assert all(sum(x in t for t in prims)==8 for x in {xx,cc})
assert tuple(sorted((xx,cc))) not in prims
exts=set().union(*[facA[z]for z in Jf])-(mid|p7|{xx,cc,yy})
assert not(exts&{v for _,v,_ in effective})
vv=[(Q(3,5),Q(4,5),0,0),(Q(5,13),0,Q(12,13),0),(Q(9,41),0,0,Q(40,41))]
x=(Q(3,5),Q(4,5),0,0);c=(Q(5,13),0,Q(12,13),0)
A={q:vv[i%3]for i,q in enumerate(sorted(exts))}
for q,v in G['boundary'].items():A[tuple(json.loads(q))]=tuple(map(Q,v))
assert A[xx]==x
assert set(A)-{xx}==exts
A[cc]=c
assert all(sum(z*z for z in t)==1 for t in A.values())
assert L['examples'][0]['args']==list(map(str,x+c+(1,0,0)))
def F(x,j=0):
 def f0(n):return Q(f(n),f(n-j))*x**(n-j)/Q(4**n*f(n)*f(n+1))
 t=sum(f0(n)for n in range(j,41));assert 0<=x<=64 and x/Q(4*(42-j)*43)<Q(1,2)
 return t,t+2*f0(41)
def exp0(x):
 z=sum(x**j/f(j)for j in range(65))
 e=abs(x)**65/f(65)/(1-abs(x)/66)
 return z-e,z+e
def kd(x,y):return m(x[0],y[0]),a(m(x[0],y[1]),m(x[1],y[0]))
W=[(Q(1),Q(1)),(Q(0),Q(0))]
for t,Y in sorted(rem):
 v=facA[t,Y];assert (xx in v)^(cc in v)
 if t=='bond':
  assert len(v)==1 and co(*Y)==(1,0);x0=A[next(iter(v))][0]
  k,z=scalar(exp0(x0),x0),exp0(x0)
 else:
  bg,d0,e0=mm([co(Y,w)for w in nb(Y)if w not in v]);assert not d0 and not e0
  assert all(co(Y,w)==(1,0)for w in v)
  j=tuple(sum(A[w][i]for w in v)+(bg if i==0 else 0)for i in range(4))
  gg=sum(v*v for v in j);z,k=F(gg),scalar(F(gg,1),2*gg)
 W=kd(W,(z,k))
raw=[tuple(map(Q,z))for z in L['examples'][0]['raw']]
Gz,Gk=[tuple(map(Q,z))for z in G['true_Z_K_S_M'][:2]]
GW=kd((Gz,Gk),W)
base=[]
for j in [0,2,4]:base.extend(kd(GW,raw[j:j+2]))
assert base[0][0]>0 and base[1][0]>0
def log(j):
 z,k,s,ks,u,ku=j
 A,B,W,d0,T=[d(c,z)for c in (s,k,u,ks,ku)]
 D=sub(d0,m(A,B));J=sub(sub(T,m(B,W)),scalar(m(A,D),2))
 return A,D,J
A0,D0,J0=log(raw);assert J0[1]<0
Amax,Dmax=[max(map(abs,z))for z in [A0,D0]]
N=489
def pad(x,e):return x[0]-e,x[1]+e
def cfg(r):
 # Exact angular Haar cap smoothing occurs before normalization.
 b=16*r
 ED=8*r*r
 ED2=Q(128,3)*r*r+32*r**4
 ee=ED+ED2/(2*(1-b))
 ek=ED+ED2/(1-b)
 rho=ee/(1-ee);cv=Q(1154700539,10**9)*rho+rho*rho
 eps=ek/(1-ee) # effective log thermal score; same averaged density.
 Jcost=3*rho+2*N*cv+2*eps+2*rho*Dmax+2*(Amax+rho)*(rho+N*cv+eps)
 zr=base[0][1]
 dz=ee*zr;dk=(ee*N+ek)*zr
 padslots=[dz,dk,dz,(ee*(N+1)+ek)*zr,2*dz,(ee*(2*N+3)+2*ek)*zr]
 data=[pad(x,e)for x,e in zip(base,padslots)]
 assert data[0][0]>0
 return dict(radius=str(r),joint_native_raw=[list(map(str,v))for v in data],joint_native_raw_approx=[list(map(float,v))for v in data],true_joint_mixed_J_upper=str(J0[1]+Jcost),true_J_upper_approx=float(J0[1]+Jcost),cost=float(Jcost),relative_Z_ratio_drift=float(ee),unnormalized_thermal_ratio_drift=float(ek),passes=J0[1]+Jcost<0)
run=[cfg(Q(1,t))for t in [225,250,300]]
assert run[0]['passes']
out=dict(scope='actual x and c independently Haar capped and genuinely integrated jointly with native G7 and source leaf; all 111 owned factors included; 489 primitive edges; log scope only this restricted corner',original_corner=dict(x=list(map(str,x)),c=list(map(str,c)),source_axis=[1,0,0],remaining_physical_args={str(list(x)):list(map(str,y))for x,y in A.items()if x in exts}),actual_merged_raw_scale='raw divided by exact native Haar mass cubed of G7 caps times square of x/c chord cap Haar mass',owned_factors=sorted(Jf),primitive_count=N,marked_primitive=marks[0],frozen_score_A_D_J=[list(map(float,z))for z in (A0,D0,J0)],results=run,full_A34=False,sha={str(p.relative_to(Path.cwd())if p.is_absolute()else p):sha256(p.read_bytes()).hexdigest()for p in [Path(__file__),native,gp,lp]})
print(json.dumps(out,indent=2))
