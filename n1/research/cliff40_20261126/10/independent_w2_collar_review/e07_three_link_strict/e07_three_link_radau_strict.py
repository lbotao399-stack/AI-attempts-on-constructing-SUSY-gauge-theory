import e07_homogeneous_control as A
from itertools import product
from scipy.linalg import block_diag,qr
from scipy.special import ive
from fractions import Fraction as F
def mm(a,b):return np.einsum('...ij,...jk->...ik',a,b,optimize=False)
import numpy as np,sys
G,B,PP=A.G,A.B,A.PP
geo,ts=A.geo,A.ts
eps=F(1,200); V=216
U=np.zeros((6,4,4));U[:,:,0]=1
U[:,1]=A.quat(1,eps);U[:,2]=A.quat(2,eps)
best=(2,) if int(sys.argv[2])==1 else (0,1,2)
for t in best:U[t,1]=A.quat(1,-eps)
rota=A.adjoint(U)
rows=[];cols=[]
for t,sp in ((3,0),(0,0),(0,129)):
 rows.extend([*range(12*t+6,12*t+12),*range(12*(t+1),12*(t+1)+6)])
 cols.extend([*range(12*((t+1)*V+sp)+6,12*((t+1)*V+sp)+12),*range(12*(t*V+sp),12*(t*V+sp)+6)])
rhs=np.eye(72)[:,[*range(12),*rows]]
roots=np.array([1,.5+1j*np.sqrt(3)/2,-.5+1j*np.sqrt(3)/2,-1,-.5-1j*np.sqrt(3)/2,.5-1j*np.sqrt(3)/2])
out=np.zeros((6,6,6,72,48),complex)
for k in product(range(6),repeat=3):
 D=np.eye(72,dtype=complex)*(4+A.m);ph=roots[list(k)]
 for t in range(6):
  I=slice(12*t,12*t+12)
  for i in (1,2,3):
   D[I,I]-=ph[i-1]*np.kron(PP[2*i],rota[t,i])+ph[i-1].conjugate()*np.kron(PP[2*i+1],rota[t,i].T)
  q=(t+1)%6;J=slice(12*q,12*q+12);sg=-1 if t==5 else 1
  D[I,J]-=sg*np.kron(PP[0],rota[t,0]);D[J,I]-=sg*np.kron(PP[1],rota[t,0].T)
 out[k]=np.linalg.solve(D,rhs)*np.r_[np.ones(36),np.full(12,(-1)**sum(k))]
GG=np.fft.ifftn(out,axes=(0,1,2)).reshape(V,6,12,48).transpose(1,0,2,3).reshape(15552,48)
Kcols=GG[cols]; Gfull=GG.reshape(1296,4,3,48)
def E(q):
 d=A.adjoint(q)-np.eye(3)
 return -block_diag(np.kron(np.eye(2),d),np.kron(np.eye(2),d.T))
def wg(n):
 mu=lambda h: ive(h,48)-(ive(h+2,48)+ive(abs(h-2),48))/2
 return np.array([(mu(0)+2*sum(mu(h)*np.cos(h*np.pi*(2*j+1)/(2*n))for h in range(1,n)))/(n*mu(0))for j in range(n)])
W1=[((1,0,0),2/21),((0,1,0),2/21),((0,0,1),2/21),((1,1,0),16/105),((1,0,1),16/105),((0,1,1),16/105),((1,1,1),9/70),((-1,1,1),9/70)]
W2=[(v,(1/15 if sum(x*x for x in v)==1 else 3/40)) for v in product((-1,0,1),repeat=3) if sum(x*x for x in v) in (1,3)]
def quad(n,L):
 for j,wt in enumerate(wg(n)):
  th=np.pi*(2*j+1)/(2*n)
  for v,a in L:yield wt*a,np.r_[np.cos(th),np.sin(th)*np.array(v)/np.linalg.norm(v)]
from decimal import Decimal as Dd,localcontext
from e07_s3_directed import exact_tables as ta,residual,fix,mul,Nfix
from e07_s3_directed_triple import exact_tables as tb
tab=ta if len(best)==1 else tb
from math import factorial
rrs=[*range(12),*([i//12*V*12+i%12+(1548 if j>=24 else 0) for j,i in enumerate(rows)])]
for g in range(4):
 rr=np.zeros((15552,12),complex)
 rr[rrs[12*g:12*(g+1)]]=np.eye(12)
 residual(Gfull[:,:,:,12*g:12*(g+1)],tab(0,geo)[0],geo,PP,A.m,rr.reshape(1296,4,3,12))
print('support',np.linalg.norm(Kcols[:,12:]),flush=True)
assert np.linalg.norm(Kcols[:,12:])<.2
def exact_rows(j,v):
 ro,F0=tab(j,geo,v)
 S=np.einsum('pi,pab->iab',F0[0,3:],B[3:]).transpose(1,0,2).reshape(12,4)
 assert np.linalg.norm(S)<.001
 YY=[]
 for t in (2,3):
  xx=np.flatnonzero(ts==t);yy=geo[1][xx,0];rr=ro[xx,0]
  dF=np.einsum('xij,xpj->xpi',rr,F0[yy])-F0[xx]
  LL=np.einsum('xpi,pab,bc->xaic',dF,B,G[0]).transpose(1,0,3,2).reshape(4,-1)
  dp=(np.einsum('xij,xbjd->xbid',rr,Gfull[yy])-Gfull[xx]).reshape(-1,48)
  assert np.linalg.norm(LL)<3 and np.linalg.norm(dp)<8
  aa,bb=mul(fix(LL),fix(dp))
  YY.append(np.array(aa,dtype=float)/Nfix**2+1j*np.array(bb,dtype=float)/Nfix**2)
 return -(YY[0]-YY[1])/2,S,ro[3*V,0]
def bessel(n):
 t=F(24**n,factorial(n));s=t
 for j in range(1,257):t*=F(576,j*(n+j));s+=t
 return s,s+t*F(576,257*(n+257))/(1-F(576,258*(n+258)))
Bhi=[bessel(n)for n in range(10)]
def mu(h):
 a,b=Bhi[h];c,d=Bhi[abs(h-2)];e,f=Bhi[h+2]
 return a-(d+f)/2,b-(c+e)/2
def df(v):return Dd(v.numerator)/Dd(v.denominator)
def dphase(n,j):
 if n==8:
  c=((1+((1+(Dd(1)/2).sqrt())/2).sqrt())/2).sqrt()
 else:
  c=((5+Dd(5).sqrt())/8).sqrt()
 s=(1-c*c).sqrt();a,b=Dd(1),Dd(0)
 for _ in range(j):a,b=a*c-b*s,b*c+a*s
 return a,b
def dq(n,L):
 pairs=[]
 for j in range(n):
  co,si=dphase(n,2*j+1)
  norm=mu(0); wt=Dd(1)
  for h in range(1,n):
   a,b=mu(h);ww=(a+b)/(norm[0]+norm[1])
   vt=[r/s for r in (a,b)for s in norm]
   assert max(vt)-min(vt)<F(1,10**60)
   wt+=2*df(ww)*dphase(n,(2*j+1)*h)[0]
  for v,a in L:
   p=sum(c*c for c in v)
   q=[co]+[si*Dd(t)/Dd(p).sqrt() for t in v]
   Q=np.array(q,dtype=float)
   pairs.append((j,wt/Dd(n)*df(a),Q,v))
 return pairs
W1=[(v,{1:F(2,21),2:F(16,105),3:F(9,70)}[sum(x*x for x in v)]) for v,_ in W1]; W2=[(v,{1:F(1,15),3:F(3,40)}[sum(x*x for x in v)]) for v,_ in W2]

with localcontext() as ctx:
 ctx.prec=70
 Q1=dq(8,W1);Q2=dq(5,W2)
 m0=mu(0); M=[df(sum(mu(h))/sum(m0)) for h in (2,4)]
 # X=w², T2=2X-1,T4=8X²-8X+1
 x=(1+M[0])/2;y=(M[1]+8*x-1)/8
 a=(x-y)/(1-x); w0=(1-x)/(1-a)
 assert 0<a<1 and 0<w0<1 and abs(w0*a+(1-w0)-x)<Dd('1e-65') and abs(w0*a*a+1-w0-y)<Dd('1e-65')
 Q3=[(float(1-w0),np.eye(12)*0.)]
 for u,b in W2:
  q=np.array([a.sqrt()]+[(1-a).sqrt()*Dd(t)/Dd(sum(v*v for v in u)).sqrt() for t in u],float)
  Q3.append((float(w0*df(b)),E(q)))
 print('radial Radau a,w0',a,w0,flush=True)
 E3s=np.stack([e for _,e in Q3]);z3=np.array([z for z,_ in Q3])
 E3K=mm(E3s,Kcols[24:]); assert np.isfinite(E3K).all()
 T=Z=baseN=baseZ=0.;jointDeltaN=0.
 worst_res=worst_mark=worst_x=0.
 for j,w,q1,d in Q1:
  Y,S,Rp=exact_rows(2*j+1,d)
  assert np.linalg.norm(Y)<24
  e1=E(q1)
  for k,z,q2,u in Q2:
   e2=E(q2)
   mat=np.concatenate((np.broadcast_to(mm(e1,Kcols[:12]),(15,12,48)),np.broadcast_to(mm(e2,Kcols[12:24]),(15,12,48)),E3K),axis=1)
   Ks=np.eye(36)+mat[:,:,12:]
   assert np.isfinite(Ks).all() and np.isfinite(mat).all()
   X=np.linalg.solve(Ks,mat[:,:,:12])
   values=np.trace(mm(mm(G[0],Y[:,:12]-mm(Y[:,12:],X)),S),axis1=1,axis2=2).real
   q,r=np.linalg.qr(Ks)
   assert np.isfinite(q).all() and np.isfinite(r).all()
   assert np.abs(mm(q,r)-Ks).max()<1e-13
   assert np.abs(mm(q.conj().swapaxes(1,2),q)-np.eye(36)).max()<1e-13
   assert np.abs(q).max()<2 and np.abs(r).max()<5
   di=np.abs(r.diagonal(axis1=1,axis2=2))
   assert di.min()>.1 and di.max()<10
   pfs=np.exp(np.log(di).sum(axis=1)/2)
   assert pfs.min()>.7 and pfs.max()<1.1
   assert np.isfinite(values).all() and np.isfinite(X).all()
   worst_res=max(worst_res,np.abs(mm(Ks,X)-mat[:,:,:12]).max());worst_mark=max(worst_mark,abs(values).max());worst_x=max(worst_x,np.linalg.norm(X,axis=(1,2)).max())
   nums=pfs*values;ww=float(z*w)
   baseN+=ww*nums[0];baseZ+=ww*pfs[0]
   T+=ww*(np.sum(z3*nums));Z+=ww*(np.sum(z3*pfs))
   jointDeltaN+=ww*(np.sum(z3*(nums-nums[0])))
 assert worst_res<1e-13 and worst_mark<1e-6 and worst_x<2
 print('exterior',best,'base N/Z',baseN,baseZ,'joint N/Z',T,Z,'joint conditional',T/Z,'delta raw',jointDeltaN,'delta conditional',T/Z-baseN/baseZ,'max res,mark,x',worst_res,worst_mark,worst_x,flush=True)
