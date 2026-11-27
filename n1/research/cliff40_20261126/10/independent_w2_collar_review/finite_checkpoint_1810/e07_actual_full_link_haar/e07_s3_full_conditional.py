import e07_homogeneous_control as A
from decimal import Decimal as Dd, localcontext
from e07_s3_directed import exact_tables,residual,signed_mark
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
from math import factorial
from fractions import Fraction as Fr
orbits=[
 ((1,0,0),Fr(2,21)),((0,1,0),Fr(2,21)),((0,0,1),Fr(2,21)),
 ((1,1,0),Fr(16,105)),((1,0,1),Fr(16,105)),((0,1,1),Fr(16,105)),
 ((1,1,1),Fr(9,70)),((-1,1,1),Fr(9,70))]
assert sum(w for _,w in orbits)==1
angular=[]; denangular=[]; span=[]
for j in range(1,16,2):
 average=Dd(0); denavg=Dd(0)
 for v,aw in orbits:
  th=2*np.pi*j/N
  q=np.r_[np.cos(th),np.sin(th)*np.array(v)/np.linalg.norm(v)]
  ff=U[ts].copy();ff[x,0]=q
  dR=A.adjoint(q)-np.eye(3)
  E=-block_diag(np.kron(np.eye(2),dR),np.kron(np.eye(2),dR.T))
  K=np.eye(12)+np.einsum('ab,bc->ac',E,Uinv[cols])
  Psrc=Dsrc-np.einsum('ab,bc->ac',Uinv,np.linalg.solve(K,np.einsum('ab,bc->ac',E,Dsrc[cols])))
  Rtrue,Ftrue=exact_tables(j,geo,v)
  X=Psrc.reshape(1296,4,3,12)
  BndR=residual(X,Rtrue,geo,PP,A.m,rhs0)
  mm=signed_mark(X,Rtrue,Ftrue,geo,G,B); qk,rk=qr(K)
  assert np.max(np.abs(qk))<2 and np.max(np.abs(rk))<5
  assert np.max(np.abs(np.einsum("ij,jk->ik",qk,rk)-K))<1e-13 and np.max(np.abs(np.einsum("ji,jk->ik",qk.conj(),qk)-np.eye(12)))<1e-13
  assert np.max(np.abs(Rtrue[x,0]-np.eye(3)-dR))<2e-14
  assert abs(float(mm))<1e-7
  with localcontext() as ctx:
   ctx.prec=70; log=Dd(0)
   for z in np.diag(rk):
    r=Fr(float(z.real))**2+Fr(float(z.imag))**2
    assert Fr(1,100)<r<100
    log+=(Dd(r.numerator)/Dd(r.denominator)).ln()/4
   wcert=log.exp();assert Dd(".8")<wcert<Dd("1.02")
   prod=wcert*Dd(mm.numerator)/Dd(mm.denominator)
   span.append(prod);average+=prod*Dd(aw.numerator)/Dd(aw.denominator)
   denavg+=wcert*Dd(aw.numerator)/Dd(aw.denominator)
 denangular.append(denavg); angular.append(average);print(j,'angular',str(average),flush=True)
with localcontext() as ctx:
 ctx.prec=70
 ct=((1+((1+(Dd(1)/2).sqrt())/2).sqrt())/2).sqrt();st=(1-ct*ct).sqrt()
 cs=[];u,v=Dd(1),Dd(0)
 for j in range(32):cs.append(u);u,v=u*ct-v*st,v*ct+u*st
 Acoef=[sum(angular)/8]+[sum(angular[j]*cs[((2*j+1)*h)%32] for j in range(8))/4 for h in range(1,8)]
 def Bessel(n):
  start=Fr(24**n,factorial(n));v=start; s=v
  for j in range(1,257):
   v*=Fr(24**2,j*(n+j));s+=v
  tail=v*Fr(24**2,257*(n+257))/(1-Fr(24**2,258*(n+258)))
  return s,s+tail
 bb=[Bessel(n) for n in range(10)]
 def mu(h):
  x,y=bb[h]; a,b=bb[h+2]; c,d=bb[abs(h-2)]
  return x-(b+d)/2,y-(a+c)/2
 norm=mu(0)
 assert norm[0]>10**15
 lows=[];highs=[]
 for h,c in enumerate(Acoef):
  a,b=mu(h)
  Bv=[u/v for u in (a,b)for v in norm]
  mlo,mhi=min(Bv),max(Bv)
  assert mhi-mlo<Fr(1,10**60)
  vals=[c*Dd(m.numerator)/Dd(m.denominator) for m in (mlo,mhi)]
  lows.append(min(vals)); highs.append(max(vals))
 dev=4*Dd('2e-11')
 print("angular polynomial",list(map(str,Acoef)))
 print("conditional gauge-weight normalized raw numerator",str(sum(lows)),str(sum(highs)))
 print("certified including nodal budget",str(sum(lows)-dev),str(sum(highs)+dev))
 assert sum(highs)+dev<Dd('0')
 denC=[sum(denangular)/8]+[sum(denangular[j]*cs[((2*j+1)*h)%32] for j in range(8))/4 for h in range(1,5)]
 den0=Dd(0)
 for h,c in enumerate(denC):
  a,b=mu(h); m=(a+b)/(norm[0]+norm[1]); den0+=c*Dd(m.numerator)/Dd(m.denominator)
 denlo=den0-Dd("8e-7"); denhi=den0+Dd("8e-7"); assert denlo>0
 L=(sum(lows)-dev)/denlo; H=(sum(highs)+dev)/denhi
 assert -Dd("2.8e-10")<L<=H<-Dd("1e-10")
 print("Pf denominator gauge-Wilson normalized",str(denlo),str(denhi))
 print("actual positive-Pf conditional D4",str(L),str(H))
 print("PASS strict negative full fixed-exterior Haar conditional numerator")
