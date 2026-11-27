import e07_homogeneous_control as A
from fractions import Fraction as F
from itertools import product
import numpy as np,sys
from scipy.linalg import qr
from scipy.optimize import linprog
from pathlib import Path
from decimal import Decimal as D,localcontext
from math import factorial
from e07_s3_directed import residual,fix,mul,Nfix
from wilson_gauge import curvature,staple
G,B,PP=A.G,A.B,A.PP
geo,ts=A.geo,A.ts
V=216; eps=F(1,200)
best=tuple(map(int,sys.argv[2])) if len(sys.argv)>2 else (2,)
U=np.zeros((6,4,4));U[:,:,0]=1; U[:,1]=A.quat(1,eps);U[:,2]=A.quat(2,eps)
for t in best:U[t,1]=A.quat(1,-eps)
R=A.adjoint(U)
f0=5*V;f1=f0+36
u0=2*V;u1=u0+1
cols=np.r_[np.arange(12),np.arange(12*u0,12*u0+12),np.arange(12*u1,12*u1+12),np.arange(12*f0,12*f0+12),np.arange(12*f1,12*f1+12)]
rhs=np.eye(72)[:,np.r_[np.arange(12),(cols[12:]//(V*12))*12+cols[12:]%12]]
roots=np.array([1,.5+1j*np.sqrt(3)/2,-.5+1j*np.sqrt(3)/2,-1,-.5-1j*np.sqrt(3)/2,.5-1j*np.sqrt(3)/2])
out=np.zeros((6,6,6,72,60),complex)
def mm(a,b):return np.einsum("...ij,...jk->...ik",a,b,optimize=False)
for k in product(range(6),repeat=3):
 mat=np.eye(72,dtype=complex)*4; ph=roots[list(k)]
 for t in range(6):
  I=slice(12*t,12*t+12)
  for a in (1,2,3):
   mat[I,I]-=ph[a-1]*np.kron(PP[2*a],R[t,a])+ph[a-1].conjugate()*np.kron(PP[2*a+1],R[t,a].T)
  q=(t+1)%6;J=slice(12*q,12*q+12);sg=-1 if t==5 else 1
  mat[I,J]-=sg*np.kron(PP[0],R[t,0]);mat[J,I]-=sg*np.kron(PP[1],R[t,0].T)
 out[k]=np.linalg.solve(mat,rhs)*np.r_[np.ones(24),np.repeat(roots[k[2]].conjugate(),12),np.ones(12),np.repeat(roots[k[0]].conjugate(),12)]
base=np.fft.ifftn(out,axes=(0,1,2)).reshape(V,6,12,60).transpose(1,0,2,3).reshape(15552,60)
def E(axis,d):
 e=np.zeros((24,24),complex)
 e[:12,12:]=-np.kron(PP[2*axis],d)
 e[12:,:12]=-np.kron(PP[2*axis+1],d.T)
 return e
def upd(A,B,E):
 return np.linalg.solve(np.eye(len(E))+mm(E,A),mm(E,B))
t5=E(1,A.adjoint(A.quat(1,-eps))-A.adjoint(A.quat(1,eps)))
H=base[:,:36]-mm(base[:,36:],upd(base[cols[36:],36:],base[cols[36:],:36],t5))
Z=H[cols[12:36]]
Hh=H.reshape(1296,4,3,36)
ns={}
exec(Path("e07_s3_directed.py").read_text().split("def residual")[0].replace("geo[0][:,0]==2",f"np.isin(geo[0][:,0],{best})").replace("nxt,prv=geo[1:];",f"field[{f0},1]=2; nxt,prv=geo[1:];"),ns)
ro,F0=ns["exact_tables"](0,geo)
for k in range(3):
 rr=np.zeros((15552,12),complex);rr[cols[12*k:12*k+12]]=np.eye(12)
 residual(Hh[...,12*k:12*k+12],ro,geo,PP,0.,rr.reshape(1296,4,3,12))
zmax=np.linalg.norm(Z[:,12:],ord=2);print("support spectral norm",zmax)
assert np.linalg.norm(Z[:,12:],ord=1)<.32 and np.linalg.norm(Z[:,12:],ord=np.inf)<.32
uu=U[ts].copy(); uu[f0,1]=A.quat(1,-eps)
sp=staple(uu,geo[1],geo[2],np.array([u0]),3)[0]
assert np.max(np.abs(sp-[6,0,0,0]))<1e-15
S=np.einsum('pi,pab->iab',F0[0,3:],B[3:]).transpose(1,0,2).reshape(12,4)
assert np.linalg.norm(S)<.001
xx=[np.flatnonzero(ts==j) for j in (2,3)]
yy=[geo[1][x,0] for x in xx]
def source(q):
 f=uu.copy();f[u0,3]=q
 flds,_=curvature(f,geo)
 assert np.max(np.abs(flds[0]-F0[0]))<1e-13
 rows=[]
 for a,b in zip(xx,yy):
  DF=flds[b]-flds[a]  # all involved temporal links unperturbed identity
  LL=np.einsum('xpi,pab,bc->xaic',DF,B,G[0]).transpose(1,0,3,2).reshape(4,-1)
  dp=(Hh[b]-Hh[a]).reshape(-1,36)
  assert np.linalg.norm(LL)<12 and np.linalg.norm(dp)<10
  h,i=mul(fix(LL),fix(dp)); rows.append((np.array(h,dtype=float)+1j*np.array(i,dtype=float))/float(Nfix**2))
 return -(rows[0]-rows[1])/2
E4=np.eye(4)
yp=source(E4[0]);yn=source(-E4[0]);yc=(yp+yn)/2
yl=np.stack([(yp-yn)/2,*[source(E4[i])-yc for i in range(1,4)]])
for q in (np.array([0.5,.5,.5,.5]),np.array([.6,.8,0.,0.])):
 assert np.max(np.abs(source(q)-yc-np.einsum("i,ijk->jk",q,yl)))<1e-13
card=[0.,0.,0.]
def val(q):
 ee=E(3,A.adjoint(q)-np.eye(3)); K=np.eye(24)+mm(ee,Z[:,12:])
 R=mm(ee,Z[:,:12]); x=np.linalg.solve(K,R)
 assert np.max(np.abs(mm(K,x)-R))<1e-13 and np.linalg.norm(x)<8
 a,b=qr(K)
 assert np.max(np.abs(mm(a,b)-K))<1e-13 and np.max(np.abs(mm(a.T.conj(),a)-np.eye(24)))<1e-13
 p=np.exp(.5*np.sum(np.log(abs(np.diag(b)))))
 y=yc+np.einsum("i,ijk->jk",q,yl)
 card[:]=[max(v,w)for v,w in zip(card,(np.linalg.norm(x),np.linalg.norm(y),np.linalg.norm(b)))]
 v=p*np.trace(mm(mm(G[0],y[:,:12]-mm(y[:,12:],x)),S)).real
 assert .5<p<1.5 and abs(v)<.01
 assert np.linalg.norm(x)<.04 and np.linalg.norm(y)<.12
 assert np.max(np.abs(a))<2 and np.max(np.abs(b))<3
 return v,p
with localcontext() as ctx:
 ctx.prec=75
 def hm(n):
  k=n+1;t=D(24)**k/D(factorial(k));s=t
  for j in range(1,201):
   t*=D(24)**2/(j*(j+k));s+=t
  assert abs(t)<D('1e-175')
  return D(2*k)*D(-48).exp()*s/D(48)
 h=[hm(n)for n in range(6)]
 def m(n,k):
  if n<0:return D(0)
  return h[n] if k==0 else (m(n+1,k-1)+m(n-1,k-1))/2
 moments=list(map(F,[m(0,k)/h[0]for k in range(6)]))
print("raw I moments", list(map(float,h)), list(map(float,moments)))

cand=[F(j,256)for j in range(-256,257)]
pows=np.array([[float(((1-x)*16)**j)for x in cand]for j in range(6)])
lp=linprog(np.arange(len(cand))*0.+np.array([float(x**6)for x in cand]),A_eq=pows,b_eq=[float(sum(F(16)**j*F((-1)**k)*F(__import__('math').comb(j,k))*moments[k]for k in range(j+1)))for j in range(6)],bounds=(0,None),method="highs")
assert lp.success
nodes=[cand[k]for k in np.flatnonzero(lp.x>1e-9)]
assert len(nodes)==6
K=[[x**j for j in range(6)]+[F(i==k)for k in range(6)]for i,x in enumerate(nodes)]
for i in range(6):
 j=next(j for j in range(i,6)if K[j][i]);K[i],K[j]=K[j],K[i];c=K[i][i];K[i]=[v/c for v in K[i]]
 for j in range(6):
  if j!=i:c=K[j][i];K[j]=[v-c*w for v,w in zip(K[j],K[i])]
weights=[sum(m*r[6+j]for m,r in zip(moments,K))for j in range(6)]
sizes=[sum(abs(r[6+j])for r in K)for j in range(6)]
assert F(".9689")<moments[1]<F(".9690")
assert all(w>F('1e-60')*z for w,z in zip(weights,sizes));assert sum(weights)==1
print("radial nodes/weights",[(str(x),float(w))for x,w in zip(nodes,weights)])
atoms=[(v,F(1,15) if sum(x*x for x in v)==1 else F(3,40))for v in product((-1,0,1),repeat=3)if sum(x*x for x in v)in(1,3)]
v0,p0=val(np.array([1.,0,0,0]))
acc=np.zeros(2,dtype=np.longdouble)
for x,w in zip(nodes,weights):
 for d,a in atoms:
  v=np.array(d,dtype=float)*np.sqrt(float(1-x*x)/sum(y*y for y in d))
  row=val(np.r_[float(x),v])
  acc+=np.asarray(row,dtype=np.longdouble)*np.longdouble(float(w*a))
print("native fixed p=I source/Pf",v0,p0,"max X,Y,R",card)
print("actual full one-link spatial Haar/Wilson means rawQ,Pf",acc.tolist(),"physical conditional ratio",float(acc[0]/acc[1]))

Qerr=3.5e-11; Perr=3e-8
bx,by=map(float,acc); rats=[(bx+s*Qerr)/(by+t*Perr)for s,t in product((-1,1),repeat=2)]
print("directed conditional interval",min(rats),max(rats))
assert max(rats)<0
