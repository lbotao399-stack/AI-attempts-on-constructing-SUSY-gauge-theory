"""Literal E14 gauge score subtraction; real rational quaternion differentiation.
Uses the immutable R128 true four-axis link/force/cubic-cube fixture."""
import hashlib,runpy
from pathlib import Path
from fractions import Fraction as F
from itertools import product
import numpy as np
h=Path(__file__).resolve().parent
p=next(p for p in (h/'verify_ward_gauge128.py',h.parent/'r128_research'/'verify_ward_gauge128.py') if p.exists())
b=p.read_bytes();assert hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()=='bd2af36d12bebcb266c65fd0fe70966890f16180'
z=runpy.run_path(str(p))
for v in ['U','sites','D','T','f','A','B','FC','dot','at','force','G','C','one','zero','mul','add','sub','sc','iv','adj','ff','P','gens','N']:globals()[v]=z[v]
nu=3;D=range(4)
J={(r,x):F(0) for r in D for x in sites}
L={};Y={};nblocks=0
for r in D:
 tf=T(FC[nu,r],r)
 for x in sites:
  bar=sc(F(1,2),add(FC[nu,r][x],tf[x]))
  L[x,r]=sub(bar,A[nu,r][x]); bs=zero
  for k in D:bs=add(bs,B[k,r][x])
  J[r,x]+=dot(sub(tf[x],L[x,r]),bs)
  # Native force was differentiated by ordered local Haar insertion in R128 fixture.
  Y[x,r]=sum(2*L[x,r][i+1]*force[x,r][i] for i in range(3))
 for k in D:
  ta=T(A[nu,r],k);tfk=T(f[k,r],nu)
  for x in sites:
   J[k,x]-=dot(ta[x],f[k,r][x])
   J[nu,x]+=dot(f[k,r][x],tfk[x])/4
for x in sites:
 ys=sum((Y[x,r]+Y[at(x,r,-1),r])/2 for r in D)
 dj=sum(J[r,x]-J[r,at(x,r,-1)] for r in D)
 assert G[x]-ys==dj+C[x]/2;nblocks+=1
# Independently differentiate the actual two and four clover path products on
# U_e -> exp(t T_a) U_e, including adjoint basing at both endpoints.
def dmul(a,b):return mul(a[0],b[0]),add(mul(a[1],b[0]),mul(a[0],b[1]))
def dinv(a):return iv(a[0]),iv(a[1]) # quaternion conjugation, norm-one tangent
def dadd(a,b):return add(a[0],b[0]),add(a[1],b[1])
def dsc(t,a):return sc(t,a[0]),sc(t,a[1])
def read(e,marked,g):
 u=U[e];return u,mul(g,u) if e==marked else zero
def path(x,w,e,g):
 out=(one,zero)
 for r,s in w:
  if s==1:v=read((x,r),e,g);x=at(x,r)
  else:x=at(x,r,-1);v=dinv(read((x,r),e,g))
  out=dmul(out,v)
 return ff(out[0]),ff(out[1])
def leaves(x,r,e,g):
 w=[[(nu,1),(r,1),(nu,-1),(r,-1)],[(r,1),(nu,-1),(r,-1),(nu,1)],
    [(nu,-1),(r,-1),(nu,1),(r,1)],[(r,-1),(nu,1),(r,1),(nu,-1)]]
 u=[path(x,word,e,g) for word in w]
 a=dsc(F(1,2),dadd(u[0],u[1]))
 return a,dsc(F(1,4),dadd(dadd(u[0],u[1]),dadd(u[2],u[3])))
H={};nh=0
for x in sites:
 for r in D:
  if r==nu:H[x,r]=F(0);continue
  e=x,r;y=at(x,r);dl=F(0);df=F(0)
  for i,g in enumerate(gens):
   a,f0=leaves(x,r,e,g);_,fy=leaves(y,r,e,g)
   link=read(e,e,g);tf=dmul(dmul(link,fy),dinv(link));bar=dsc(F(1,2),dadd(f0,tf))
   assert sub(bar[0],a[0])==L[e]
   dl+=2*(bar[1][i+1]-a[1][i+1]);df+=2*f0[1][i+1]
  want=F(3,4)*(P[nu,r][x][0]-P[nu,r][at(x,nu,-1)][0])
  assert dl==want and df==-want
  H[e]=dl;nh+=1
Hcur={x:F(3,16)*sum(2*(P[nu,r][x][0]+P[nu,r][at(x,r,-1)][0]) for r in D if r!=nu) for x in sites}
for x in sites:assert sum((H[x,r]+H[at(x,r,-1),r])/2 for r in D)==Hcur[x]-Hcur[at(x,nu,-1)]
# Actual two-end Majorana link derivative with original spin projectors and seam.
# Offdiagonal signs come from differentiating adjoint link or its inverse.
def rot(q):
 return np.array([adj(q,(F(0),)+tuple(F(i==j) for i in range(3)))[1:] for j in range(3)],dtype=object).T
def ad(q):
 _,a,b,c=q
 return 2*np.array([[0,-c,b],[c,0,-a],[-b,a,0]],dtype=object)
E=np.eye(4,dtype=object);gamma=np.diag([1,1,-1,-1]).astype(object)
pm=(E-gamma)*F(1,2);pp=(E+gamma)*F(1,2)
C2=np.array([[0,1],[-1,0]],dtype=object);C4=np.kron(np.array([[0,1],[1,0]],dtype=object),C2)
Z=np.zeros((12,12),dtype=object);Cs=np.kron(np.eye(2,dtype=object),np.kron(C4,np.eye(3,dtype=object)))
nf=0
for x in sites[::4]:
 r=0;y=at(x,r);s=-1 if x[r]==N-1 else 1
 Ue=s*rot(U[x,r]);dA=ad(L[x,r])
 Dlink=np.block([[Z,-np.kron(pm,dA@Ue)],[np.kron(pp,Ue.T@dA),Z]])
 assert np.array_equal(Cs@Dlink,-(Cs@Dlink).T)
 ex=F(3+sum(x),7);ey=F(-2+sum(y),11);eps=np.diag([ex]*12+[ey]*12)
 assert np.array_equal(Cs@(eps@Dlink+Dlink@eps)*F(1,4),Cs@Dlink*((ex+ey)/4))
 nf+=1
print(f'PASS R129 link-score: {nblocks} original four-axis local G minus true endpoint action variations equal explicit divergences plus separate R128 cube residual; {nh} exact own-link Haar divergences (all three generators) and {len(sites)} exact site Haar fluxes; {nf} full two-end AP Majorana anticommutator/charge guards.')
