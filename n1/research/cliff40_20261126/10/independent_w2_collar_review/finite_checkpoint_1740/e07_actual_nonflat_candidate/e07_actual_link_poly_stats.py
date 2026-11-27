import e07_homogeneous_control as A
from itertools import product
from scipy.linalg import block_diag
import numpy as np
G,B,PP=A.G,A.B,A.PP
geo=A.geo; ts=A.ts; V=216
eps=A.F(1,200)
U=np.zeros((6,4,4)); U[:,:,0]=1
U[:,1]=A.quat(1,eps);U[:,2]=A.quat(2,eps)
U[2,1]=A.quat(1,-eps)
R=A.adjoint(U); e=3; x=e*V; y=x+V
rr=np.r_[6+12*e:12+12*e,12*(e+1):6+12*(e+1)]
cols=np.r_[6+12*y:12+12*y,12*x:6+12*x]
rhs=np.eye(72)[:,np.r_[0:12,rr]]
qroots=np.array([1,.5+1j*np.sqrt(3)/2,-.5+1j*np.sqrt(3)/2,-1,-.5-1j*np.sqrt(3)/2,.5-1j*np.sqrt(3)/2])
rec=np.zeros((6,6,6,72,24),complex)
for k in product(range(6),repeat=3):
 D=np.eye(72,dtype=complex)*(4+A.m);ph=qroots[list(k)]
 for t in range(6):
  I=slice(12*t,12*(t+1))
  for i in (1,2,3):
   D[I,I]-=ph[i-1]*np.kron(PP[2*i],R[t,i])+ph[i-1].conjugate()*np.kron(PP[2*i+1],R[t,i].T)
  q=(t+1)%6;J=slice(12*q,12*(q+1));sg=-1 if t==5 else 1
  D[I,J]-=sg*np.kron(PP[0],R[t,0]);D[J,I]-=sg*np.kron(PP[1],R[t,0].T)
 rec[k]=np.linalg.solve(D,rhs)
g=np.fft.ifftn(rec,axes=(0,1,2)).reshape(216,6,12,24).transpose(1,0,2,3).reshape(15552,24)
Dsrc=g[:,:12];Uinv=g[:,12:]
source=np.eye(12).reshape(4,3,12)
import ward_sample as native
N=32; marks=[];weights=[];rmax=0; ss=0; ll=0; mx=0
for j in range(N):
  th=2*np.pi*j/N
  q=np.array([np.cos(th),0,0,np.sin(th)])
  ff=U[ts].copy(); ff[x,0]=q
  dR=A.adjoint(q)-np.eye(3)
  E=-block_diag(np.kron(np.eye(2),dR),np.kron(np.eye(2),dR.T))
  K=np.eye(12)+np.einsum('ab,bc->ac',E,Uinv[cols])
  Psrc=Dsrc-np.einsum('ab,bc->ac',Uinv,np.linalg.solve(K,np.einsum('ab,bc->ac',E,Dsrc[cols])) )
  Psrc=Psrc.reshape(1296,4,3,12)
  wk,ro=native.shifts(ff,geo)
  res=(4+A.m)*Psrc+native.hop(Psrc,wk,ro);res[0]-=source
  rmax=max(rmax,float(np.linalg.norm(res.reshape(-1,12))))
  F,_=A.curvature(ff,geo)
  S=np.einsum('pi,pab->iab',F[0,3:],B[3:])
  ss=max(ss,float(np.linalg.norm(S))); mx=max(mx,float(np.max(np.abs(Psrc))))
  Y=[]
  Psrc=Psrc.reshape(1296,4,3,4,3)
  for t in (2,3):
   xx=np.flatnonzero(ts==t); yy=wk[0,xx]; ro0=ro[0,xx]
   delta=np.einsum('xij,xpj->xpi',ro0,F[yy])-F[xx]
   L=np.einsum('xpi,pab,bc->xaic',delta,B,G[0])
   ll=max(ll,float(np.linalg.norm(L)))
   dp=np.einsum('xij,xbjdq->xbidq',ro0,Psrc[yy])-Psrc[xx]
   at=np.einsum('xaib,xbidj->adj',L,dp,optimize=True)
   Y.append(-np.trace(G[0]@np.einsum('adj,jdb->ab',at,S)))
  lm=np.log(np.abs(np.diag(np.linalg.qr(K,mode='r')))).sum()/2
  w=np.exp(lm); weights.append(w)
  marks.append(w*((Y[0]-Y[1])/2).real)
def show(y,n):
  a=np.fft.fft(np.array(y))/N
  assert np.max(np.abs(a[n+1:N-n]))<2e-12
  return [float(a[0].real)],[(float(2*a[i].real),float(-2*a[i].imag)) for i in range(1,n+1)]
print('residual Fmax',rmax)
print('Pf series',show(weights,4));print('D4 Pf series',show(marks,7)); print('range',min(marks),max(marks))
print("Smax Lmax Xmax",ss,ll,mx)
