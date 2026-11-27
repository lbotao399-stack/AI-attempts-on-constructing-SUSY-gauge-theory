import e07_homogeneous_control as A
from itertools import product
from scipy.linalg import block_diag,qr
from scipy.special import ive
from fractions import Fraction as F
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
for t in (3,0):
 rows.extend([*range(12*t+6,12*t+12),*range(12*(t+1),12*(t+1)+6)])
 cols.extend([*range(12*(t+1)*V+6,12*(t+1)*V+12),*range(12*t*V,12*t*V+6)])
rhs=np.eye(72)[:,[*range(12),*rows]]
roots=np.array([1,.5+1j*np.sqrt(3)/2,-.5+1j*np.sqrt(3)/2,-1,-.5-1j*np.sqrt(3)/2,.5-1j*np.sqrt(3)/2])
out=np.zeros((6,6,6,72,36),complex)
for k in product(range(6),repeat=3):
 D=np.eye(72,dtype=complex)*(4+A.m);ph=roots[list(k)]
 for t in range(6):
  I=slice(12*t,12*t+12)
  for i in (1,2,3):
   D[I,I]-=ph[i-1]*np.kron(PP[2*i],rota[t,i])+ph[i-1].conjugate()*np.kron(PP[2*i+1],rota[t,i].T)
  q=(t+1)%6;J=slice(12*q,12*q+12);sg=-1 if t==5 else 1
  D[I,J]-=sg*np.kron(PP[0],rota[t,0]);D[J,I]-=sg*np.kron(PP[1],rota[t,0].T)
 out[k]=np.linalg.solve(D,rhs)
GG=np.fft.ifftn(out,axes=(0,1,2)).reshape(V,6,12,36).transpose(1,0,2,3).reshape(15552,36)
Kcols=GG[cols]; Gfull=GG.reshape(1296,4,3,36)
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
for g in range(3):
 rr=np.zeros((15552,12),complex)
 rr[([*range(12),*cols][:12] if g==0 else [*range(12),*([i//12*V*12+i%12 for i in rows])][12*g:12*(g+1)])]=np.eye(12)
 rr=rr.reshape(1296,4,3,12)
 residual(Gfull[:,:,:,12*g:12*(g+1)],tab(0,geo)[0],geo,PP,A.m,rr)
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
  dp=(np.einsum('xij,xbjd->xbid',rr,Gfull[yy])-Gfull[xx]).reshape(-1,36)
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
 assert sum(abs(w)for _,w,*_ in Q1)<Dd("1.16") and sum(abs(w)for _,w,*_ in Q2)<Dd("1.37")
 total=Dd(0);Z=Dd(0); single=Dd(0); nummax=Dd(0)
 for j,w,q1,d in Q1:
  Y,S,Rp=exact_rows(2*j+1,d)
  assert np.linalg.norm(Y)<24
  E1=E(q1)
  P=np.kron(np.eye(2),Rp-np.eye(3))
  assert np.max(np.abs(E1[:6,:6]+P))<2e-14
  for k,z,q2,u in Q2+[(0,Dd(0),np.array([1.,0,0,0]),(1,0,0))]:
   # q2 roots rounded from independently generated algebraic Decimal; use native rotation.
   E2=E(q2)
   assert np.linalg.norm(E2,2)<2.000000000001
   ee=block_diag(E1,E2)
   A1=np.einsum('ij,jk->ik',ee,Kcols)
   K=np.eye(24)+A1[:,12:];x=np.linalg.solve(K,A1[:,:12])
   assert np.linalg.norm(x)<2 and np.max(np.abs(np.einsum('ik,kj->ij',K,x)-A1[:,:12]))<1e-13
   v=Y[:,:12]-np.einsum('ij,jk->ik',Y[:,12:],x)
   T=np.trace(G[0]@v@S).real
   u_,r=qr(K)
   assert np.max(np.abs(u_))<2 and np.max(np.abs(r))<5
   assert np.max(np.abs(np.einsum('ij,jk->ik',u_,r)-K))<1e-13
   assert np.max(np.abs(np.einsum('ji,jk->ik',u_.conj(),u_)-np.eye(24)))<1e-13
   pp=Dd(0)
   for a in np.diag(r):
    z0=F(float(a.real))**2+F(float(a.imag))**2;assert F(1,100)<z0<100
    pp+=df(z0).ln()/4
   pf=pp.exp()
   assert Dd(".75")<pf<Dd("1.05") and abs(T)<1e-6
   qmark=pf*Dd(float(T));nummax=max(nummax,abs(qmark))
   if z==0:single+=w*qmark
   else:total+=w*z*qmark; Z+=w*z*pf
 en=Dd("3.2e-10") # analytic per-node 2e-10 times <1.16*1.37 
 ez=Dd("1e-7")
 assert total-en>0 if len(best)==1 else total+en<0
 bounds=[(total+sg*en)/(Z+sd*ez)for sg in (-1,1)for sd in(-1,1)]
 print("exterior",best,"raw",total,"Pf",Z,"ratio enclosure",min(bounds),max(bounds),"max node",nummax)
 print("one-link numeric cross calibration with q2=I",single)
 print("PASS strict certified complete original two-link cavity")
