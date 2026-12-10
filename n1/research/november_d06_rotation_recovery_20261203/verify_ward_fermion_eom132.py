#!/usr/bin/env python3
"""Targeted exact verification of the actual R132 AP Wilson field-change source.
No independent hard-gap/continuum theorem is tested."""
from pathlib import Path
from itertools import product
from random import Random
import hashlib
import sympy as s
here=Path(__file__).resolve().parent;root=here.parent;repo=here.parents[2]
pins={
 'r129_research/ward_link_eom129.md':'3aa553bd9eeb47eeb166b3c7ba95a1879f79b658',
 'r116_research/fermion_stress116.md':'9e596893d82c9b2b042393efe0a6ad689a0c2fde',
 'r116_research/fermion_stress_review116.md':'ba6613a7ea1a82567eb092ad54ee1d434a14e7d1',
 'r117_research/reverse117.md':'a48f29d6d76e4d931a4ffdf4d8e7053cc01b362a',
 'r117_research/flip117.md':'2f262908c32852321d5754cd941755124641bc73',
 'r127_research/ward127.md':'b2632951aa62365ef79267b0f9095ae3464ac8be',
 'r130_research/reverse_gate130.md':'bb4e1890ae2722e526f450ccc87bf512fe5fa3f3',
 'r132_leads/historical/n1/research/overlap_adjoint_20261205/covariant_translation_stress_dec09.md':'c0622959cf28b586e86b71bf18abdea4ca146998'
}
for p,h in pins.items():
 name=Path(p).name
 choices=[here/name,root/p]
 if name=='covariant_translation_stress_dec09.md':
  choices.extend([repo/'n1/research/overlap_adjoint_20261205/covariant_translation_stress_dec09.md',
                  repo.parent/'historical/n1/research/overlap_adjoint_20261205/covariant_translation_stress_dec09.md'])
 ok=False
 for f in choices:
  if f.is_file():
   b=f.read_bytes();ok |= hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==h
 assert ok,(p,h)
R=s.Rational;I=s.I;rng=Random(132221)
def eq(a,b):return all(s.expand(x)==0 for x in s.SparseMatrix(a-b).todok().values())
def kron(a,b):return s.kronecker_product(s.SparseMatrix(a),s.SparseMatrix(b))
def adj(q):
 t,x,y,z=q
 return s.Matrix([[t*t+x*x-y*y-z*z,2*(x*y-t*z),2*(x*z+t*y)],
                  [2*(x*y+t*z),t*t-x*x+y*y-z*z,2*(y*z-t*x)],
                  [2*(x*z-t*y),2*(y*z+t*x),t*t-x*x-y*y+z*z]])
pool=[(1,0,0,0),(R(1,2),)*4]+[tuple(R(3,5) if a==0 else R(4*sg,5) if a==i else 0 for a in range(4)) for i in (1,2,3) for sg in(-1,1)]
N=4;sites=list(product(range(N),repeat=2));index={x:i for i,x in enumerate(sites)};d=3*len(sites)
def neighbor(x,a):
 y=list(x);y[a]=(y[a]+1)%N;return tuple(y)
def shift(a):
 M={}
 for x in sites:
  y=neighbor(x,a);U=adj(rng.choice(pool))*(-1 if x[a]==N-1 else 1)
  for j,k in product(range(3),repeat=2):
   if U[j,k]:M[3*index[x]+j,3*index[y]+k]=U[j,k]
 return s.SparseMatrix(d,d,M)
eps=s.Matrix([[0,1],[-1,0]]);z=s.zeros(2);gt4=s.diag(1,1,-1,-1)
pauli=[s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-I],[I,0]]),s.diag(1,-1)]
gsp4=[s.BlockMatrix([[z,I*p],[-I*p,z]]).as_explicit() for p in pauli]
Ch4=s.BlockMatrix([[z,eps],[eps,z]]).as_explicit()
g54=gt4*gsp4[0]*gsp4[1]*gsp4[2]
Id=s.eye(4*d);C=kron(Ch4,s.eye(d));G5=kron(g54,s.eye(d));Gt=kron(gt4,s.eye(d))
charge=lambda A:-C*A.T*C
t0,t1=shift(0),shift(1)
Ts=[kron(s.eye(4),t0),kron(s.eye(4),t1)]
Nt=(Ts[0]-Ts[0].T)/2
nsource=nprofile=nreality=0
for g in gsp4:
 Gam=[Gt,kron(g,s.eye(d))]
 Pm=[(Id-v)/2 for v in Gam];Pp=[(Id+v)/2 for v in Gam]
 Ht=Pm[0]*Ts[0]+Pp[0]*Ts[0].T
 Hs=Pm[1]*Ts[1]+Pp[1]*Ts[1].T
 D=(4-R(1,37))*Id-Ht-Hs
 assert eq(Nt*Ht,Ht*Nt);nsource+=1
 assert eq(Nt*Hs-Hs*Nt,-(Nt*D-D*Nt));nsource+=1
 for k in range(3):
  val={x:rng.randrange(-3,4) for x in sites}
  phi=kron(s.eye(4),s.diag(*[val[x] for x in sites for j in range(3)]))
  G=(phi*Nt+Nt*phi)/2
  assert eq(charge(G),-G) and eq(G.H,-G) and eq(G5*G,G*G5) and s.trace(G)==0;nreality+=4
  Escore=-(G*D-D*G)
  assert eq(charge(Escore),Escore) and eq(Escore.H,G5*Escore*G5);nreality+=2
  # Native finite lower-anchor forward difference, including both AP seams.
  bs=[]
  for a in (0,1):
   f=kron(s.eye(4),s.diag(*[val[neighbor(x,a)]-val[x] for x in sites for j in range(3)]))
   assert eq(phi*Ts[a]-Ts[a]*phi,-f*Ts[a]);nprofile+=1
   assert eq(phi*Ts[a].T-Ts[a].T*phi,Ts[a].T*f);nprofile+=1
   bs.append(-Pm[a]*f*Ts[a]+Pp[a]*Ts[a].T*f)
  assert eq(phi*D-D*phi,-sum(bs,s.zeros(Id.rows)));nprofile+=1
  kinetic=sum(((B*Nt+Nt*B)/2 for B in bs),s.zeros(Id.rows))
  Rcross=(phi*(Nt*Hs-Hs*Nt)+(Nt*Hs-Hs*Nt)*phi)/2
  assert eq(Rcross,Escore-kinetic);nsource+=1
  assert eq((C*Rcross).T,-C*Rcross) and eq(C*Rcross,C*(Escore-kinetic));nsource+=2
print('8 source pins; exact original AP Wilson charge/trace and reality:',nreality,
      '; lower-anchor temporal and spatial differencing:',nprofile,
      '; genuine Rcross / native EOM / complete kinetic source identities:',nsource)
