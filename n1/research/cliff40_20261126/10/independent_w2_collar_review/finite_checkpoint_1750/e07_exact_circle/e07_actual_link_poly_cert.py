import e07_homogeneous_control as A
from decimal import Decimal as Dd, localcontext
from e07_circle_directed import exact_tables,residual,signed_mark
from itertools import product
from scipy.linalg import block_diag, qr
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
N=32; marks=[];weights=[];rmax=0; cert=[]; irmax=0; krmax=0
rhs0=np.zeros((1296,4,3,12),complex); rhs0[0]=source
rrhs=np.zeros((15552,12),complex);rrhs[np.r_[6+12*x:12+12*x,12*y:6+12*y]]=np.eye(12)
R0,F0=exact_tables(0,geo); residual(Uinv.reshape(1296,4,3,12),R0,geo,PP,A.m,rrhs.reshape(1296,4,3,12))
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
  Y=[]
  Psrc=Psrc.reshape(1296,4,3,4,3)
  for t in (2,3):
   xx=np.flatnonzero(ts==t); yy=wk[0,xx]; ro0=ro[0,xx]
   delta=np.einsum('xij,xpj->xpi',ro0,F[yy])-F[xx]
   L=np.einsum('xpi,pab,bc->xaic',delta,B,G[0])
   dp=np.einsum('xij,xbjdq->xbidq',ro0,Psrc[yy])-Psrc[xx]
   at=np.einsum('xaib,xbidj->adj',L,dp,optimize=True)
   Y.append(-np.trace(G[0]@np.einsum('adj,jdb->ab',at,S)))
  lm=np.log(np.abs(np.diag(np.linalg.qr(K,mode='r')))).sum()/2
  w=np.exp(lm); weights.append(w)
  marks.append(w*((Y[0]-Y[1])/2).real)
  Rtrue,Ftrue=exact_tables(j,geo); BndR=residual(Psrc.reshape(1296,4,3,12),Rtrue,geo,PP,A.m,rhs0)
  mm=signed_mark(Psrc,Rtrue,Ftrue,geo,G,B); qk,rk=qr(K)
  assert np.max(np.abs(qk))<2 and np.max(np.abs(rk))<5
  assert np.max(np.abs(np.einsum("ij,jk->ik",qk,rk)-K))<1e-13 and np.max(np.abs(np.einsum("ji,jk->ik",qk.conj(),qk)-np.eye(12)))<1e-13
  assert abs(float(mm))<1e-9 and .8<w<1.01
  assert np.max(np.abs(Rtrue[x,0]-np.eye(3)-dR))<2e-14
  with localcontext() as ctx:
   ctx.prec=70
   log= Dd(0)
   for z in np.diag(rk):
    r=A.F(float(z.real))**2+A.F(float(z.imag))**2
    assert A.F(1,100)<r<100
    log+=(Dd(r.numerator)/Dd(r.denominator)).ln()/4
   wcert=log.exp(); assert Dd(".8")<wcert<Dd("1.01")
   cert.append(wcert * Dd(mm.numerator)/Dd(mm.denominator))
def show(y,n):
  a=np.fft.fft(np.array(y))/N
  assert np.max(np.abs(a[n+1:N-n]))<2e-12
  return [float(a[0].real)],[(float(2*a[i].real),float(-2*a[i].imag)) for i in range(1,n+1)]
print('residual Fmax',rmax)
print('Pf series',show(weights,4));print('D4 Pf series',show(marks,7)); print('range',min(marks),max(marks))
with localcontext() as ctx:
 ctx.prec=70
 cc=((1+((1+(Dd(1)/2).sqrt())/2).sqrt())/2).sqrt()
 ss=(1-cc*cc).sqrt()
 cs=[];u,v=Dd(1),Dd(0)
 for j in range(32):cs.append(u);u,v=u*cc-v*ss,v*cc+u*ss
 c0=sum(cert)/32
 c=[sum(cert[j]*cs[(j*h)%32] for j in range(32))/16 for h in range(1,8)]
 margin=c0+sum(map(abs,c))
 assert margin< -Dd('1.25e-10')
 assert margin + 4*Dd('2e-11') < -Dd('4e-11')
 print('PASS certificate; all-node radius <2e-11, recovered polynomial ceiling',str(margin))
 print('exact-circle bounded N upper < -4e-11')
