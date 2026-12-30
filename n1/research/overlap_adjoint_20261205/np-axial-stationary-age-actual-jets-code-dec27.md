# Standalone reproducibility scripts: stationary ideal age second jet

Suggested filenames check_np_axial_age_actual_B.py and check_np_axial_age_native_D2.py. NumPy and SciPy; no file dependency. Exact Clifford/spec definitions inlined from the prior local checker Git blob 7a7565476dbcecf185f4808a290a47db4522b5aa, replacing only its runpy import. Original executions used that exact same imported definitions. Scripts are analytical/numerical ideal L3,J6,κ=1 diagnostics, no physical NLO or actual admitted-L certificate.

## check_np_axial_age_actual_B.py
```python
import numpy as np,itertools as it,runpy,math,sys
from math import pi
G=np.array([[[0,0,0,-1j],[0,0,-1j,0],[0,1j,0,0],[1j,0,0,0]],[[0,0,0,-1],[0,0,1,0],[0,1,0,0],[-1,0,0,0]],[[0,0,-1j,0],[0,0,0,1j],[1j,0,0,0],[0,-1j,0,0]],[[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]]],complex)
I=np.eye(4,dtype=complex);Gam=np.diag([1,1,-1,-1]).astype(complex)
assert np.max(abs(Gam-G[0]@G[1]@G[2]@G[3]))==0
def spec(k):
 w=3-np.sum(np.cos(k),axis=-1); v=np.sin(k)
 h=Gam@(w[:,None,None]*I+1j*np.einsum('nm,mab->nab',v,G))
 e=np.sqrt(w*w+np.sum(v*v,axis=-1))
 s=h/e[:,None,None]
 return e,[(I-s)/2,(I+s)/2]
PP=(I+Gam)/2;PM=(I-Gam)/2
L=3;J=6;kap=1.;n=L**4;patch=(2*J+6)*L;patch+=1-patch%2
res=np.array(list(it.product(range(-(L-1)//2,(L+1)//2),repeat=4))); assert len(res)==n
idx={tuple(r):i for i,r in enumerate(res)}
tree=[]
for r in res:
 nz=np.flatnonzero(r)
 if not len(nz):continue
 mu=(nz[-1] if len(sys.argv)>3 and sys.argv[3]=='reverse' else nz[0]);a=r.copy()
 if a[mu]>0:a[mu]-=1
 tree.append(4*idx[tuple(a)]+mu)
active=np.array([i for i in range(4*n) if i not in tree]);assert len(active)==3*n+1
subs={mu:[(tuple(j for j in range(4) if j!=mu and mask>>sum(i!=mu for i in range(j))&1),math.factorial(mask.bit_count())*math.factorial(3-mask.bit_count())/24) for mask in range(8)] for mu in range(4)}
def B(t,M):
 r=np.arange(-(M-1)//2,(M+1)//2);return np.mean(np.exp(1j*t[...,None]*r),axis=-1)
def Bprime(t,M):
 r=np.arange(-(M-1)//2,(M+1)//2);return np.mean(1j*r*np.exp(1j*t[...,None]*r),axis=-1)
def powB(t,j):return B(t,L)**j
def weights(k):return np.prod(powB(k,4),axis=-1)
def pathmom(k,ell,mu):
 # fine spin momentum k array, gauge ell one vector; root-to-end coordinate path derivative
 A=powB(k+ell,4);Z=powB(k,4);den=np.expm1(1j*ell[mu])
 if abs(den)<1e-12:fac=4*B(k[:,mu],L)**3*Bprime(k[:,mu],L)/1j
 else:fac=(A[:,mu]-Z[:,mu])/den
 out=np.zeros(len(k),complex)
 for before,w in subs[mu]:
  after=tuple(i for i in range(4) if i!=mu and i not in before)
  out+=w*np.prod(A[:,before],axis=1)*np.prod(Z[:,after],axis=1)
 return fac*out
def psi(k):
 U=B(k,patch);W=powB(k,J)
 out=np.zeros((len(k),4),complex)
 for mu in range(4):
  den=np.expm1(1j*k[:,mu]);good=abs(den)>1e-12
  a=np.zeros(len(k),complex);b=a.copy();a[good]=(U[good,mu]-1)/den[good];b[good]=(U[good,mu]-W[good,mu])/den[good]
  for before,w in subs[mu]:
   after=tuple(i for i in range(4) if i!=mu and i not in before)
   fac=np.prod(U[:,before],axis=1);out[:,mu]+=w*fac*(-a+b*np.prod(W[:,after],axis=1))
 return out
def alias(q):return (q+2*pi*res)/L
def gaugecov(p):
 k=alias(p);q=np.expm1(1j*k);qp=np.expm1(1j*p)
 f=np.prod(powB(k,J),axis=1)[:,None]*np.sum(np.exp(1j*k[:,:,None]*np.arange(L)),axis=2)
 ps=psi(k);Qr=np.zeros((n,4,4),complex)
 for l in range(n):Qr[l]=np.diag(f[l])+qp[:,None]*ps[l,None,:]
 e=np.max(abs(np.einsum('lmn,ln->lm',Qr,q)-qp[None,:]))
 assert e<3e-10,e
 U=np.exp(1j*res@k.T)/L**2
 U4=np.kron(U,np.eye(4));K=np.zeros((4*n,4*n),complex)
 for l in range(n):K[4*l:4*l+4,4*l:4*l+4]=np.vdot(q[l],q[l])*I-q[l,:,None]*q[l,None,:].conj()
 Qflat=Qr.transpose(1,0,2).reshape(4,4*n)/L**2
 Qres=Qflat@U4.conj().T
 Hess=(U4@K@U4.conj().T+kap*Qres.conj().T@Qres)[np.ix_(active,active)]
 ev=np.linalg.eigvalsh(Hess);assert ev[0]>1e-8,ev[0]
 # covariance alias alpha=U* active a_res
 W=U4.conj().T[:,active]
 C=W@np.linalg.solve(Hess,W.conj().T)
 return C,ev[0],e
def freek(k):
 om,E=spec(k);P=E[1]
 D=PM+Gam@P;Di=np.linalg.inv(D)
 return Di-I,Di,P,om,E
def coarse(q):
 k=alias(q);K,_,_,_,_=freek(k)
 Kc=np.sum(weights(k)[:,None,None]**2*K,axis=0)/L
 Dc=np.linalg.inv(I+Kc);Pc=Gam@(Dc-PM)
 assert np.max(abs(Pc-Pc.conj().T))<2e-9 and np.max(abs(Pc@Pc-Pc))<2e-9
 return Kc,Dc,Pc
def Bminus(q,mu=0):
 _,_,P=coarse(q);d=np.zeros(4);d[mu]=1e-5
 dp=(coarse(q+d)[2]-coarse(q-d)[2])/(2*d[mu])
 return -1j*P@dp@(I-P)
def Crows(q,elllist):
 # linear coarse graph response arrays for q -> q + L ell (all ell share coarse momentum mod 2pi)
 k=alias(q);K,Di,Pin,om,Ein=freek(k);wi=weights(k)
 _,Dci,Pci=coarse(q);qo=(q+L*elllist[0]+pi)%(2*pi)-pi
 _,Dco,Pco=coarse(qo)
 out=np.zeros((len(elllist),4,4,4),complex)
 for l,ell in enumerate(elllist):
  ko=k+ell;Ko,Doi,Pout,oo,Eout=freek(ko);wo=weights(ko);den=(om+oo)[:,None,None]
  for nu in range(4):
   theta=k[:,nu]+ell[nu]/2
   v=Gam@(np.cos(theta)[:,None,None]*G[nu]-1j*np.sin(theta)[:,None,None]*I)*np.exp(-1j*ell[nu]/2)
   dp=(Eout[0]@v@Ein[1]+Eout[1]@v@Ein[0])/den
   dK=-Doi@(Gam@dp)@Di
   ml=pathmom(k,ell,nu);mr=-pathmom(ko,-ell,nu).conj()
   delta=np.sum((wo*wi)[:,None,None]*dK+(ml*wi)[:,None,None]*K+(wo*mr)[:,None,None]*Ko,axis=0)/L**3
   out[l,nu]=(I-Pco)@Gam@(-Dco@delta@Dci)@Pci
 # check linear fine gauge gradient projects to root only: output C_q δg at each ell same after q(p) contraction
 dg=np.expm1(1j*elllist)
 Ward=np.einsum('ln,lnij->lij',dg,out)
 err=np.max(abs(Ward-Ward[0]))
 assert err<2e-8,err
 return out.reshape(-1,4,4),err
def gaugecov_alt(p):
 k=alias(p);q=np.expm1(1j*k);qp=np.expm1(1j*p);ds=np.sum(abs(q)**2,axis=1)
 f=np.prod(powB(k,J),axis=1)[:,None]*np.sum(np.exp(1j*k[:,:,None]*np.arange(L)),axis=2)
 ps=psi(k);Qr=np.zeros((n,4,4),complex)
 for l in range(n):Qr[l]=np.diag(f[l])+qp[:,None]*ps[l,None,:]
 Q=Qr.transpose(1,0,2).reshape(4,4*n)/L**2
 Gt=np.zeros((4*n,4*n),complex);l0=idx[(0,0,0,0)]
 for l in range(n):
  if ds[l]<1e-14:Gt[4*l:4*l+4,4*l:4*l+4]=(L**2/kap)*I
  else:Gt[4*l:4*l+4,4*l:4*l+4]=(I-q[l,:,None]*q[l,None,:].conj()/ds[l])/ds[l]
 dp=np.vdot(qp,qp).real
 if dp<1e-14:return Gt
 Pt=I-qp[:,None]*qp[None,:].conj()/dp
 A=Pt@Q
 Gcond=Gt-Gt@A.conj().T@np.linalg.solve(I/kap+A@Gt@A.conj().T,A@Gt)
 rr=np.zeros(4*n,complex);rr[4*l0:4*l0+4]=L**2*q[l0]
 T=np.eye(4*n)-rr[:,None]@(qp.conj()[None,:]@Q)/dp
 C=T@Gcond@T.conj().T+rr[:,None]*rr[None,:].conj()/(kap*dp)
 return C

def pathmom_all(k,ell,mu):
 # arrays (gauge aliases, incoming fermion aliases)
 A=powB(k[None,:,:]+ell[:,None,:],4)
 Z=powB(k,4)[None,:,:]
 den=np.expm1(1j*ell[:,mu])[:,None]
 d=4*B(k[:,mu],L)**3*Bprime(k[:,mu],L)/1j
 fac=np.zeros((len(ell),len(k)),complex)
 good=abs(den[:,0])>1e-12
 fac[good]=(A[good,:,mu]-Z[:,:,mu])/den[good]
 fac[~good]=d
 out=np.zeros_like(fac)
 for before,w in subs[mu]:
  after=tuple(i for i in range(4) if i!=mu and i not in before)
  out+=w*np.prod(A[:,:,before],axis=2)*np.prod(Z[:,:,after],axis=2)
 return fac*out
def pathmom_var(k0,ell,mu):
 # k0(l,k) varies with gauge alias; ell(l) accordingly
 A=powB(k0+ell[:,None,:],4);Z=powB(k0,4)
 den=np.expm1(1j*ell[:,mu])[:,None];d=4*B(k0[:,:,mu],L)**3*Bprime(k0[:,:,mu],L)/1j
 fac=np.zeros((len(ell),k0.shape[1]),complex);good=abs(den[:,0])>1e-12
 fac[good]=(A[good,:,mu]-Z[good,:,mu])/den[good]
 fac[~good]=d[~good]
 out=np.zeros_like(fac)
 for before,w in subs[mu]:
  after=tuple(i for i in range(4) if i!=mu and i not in before)
  out+=w*np.prod(A[:,:,before],axis=2)*np.prod(Z[:,:,after],axis=2)
 return fac*out
def Crows_fast(q,ell):
 k=alias(q);Ki,Di,_,om,Ei=freek(k);wi=weights(k)
 ko=k[None,:,:]+ell[:,None,:];flat=ko.reshape(-1,4)
 K,D,_,oo,Eo=freek(flat);n1,n2=ko.shape[:2]
 K=K.reshape(n1,n2,4,4);D=D.reshape(n1,n2,4,4);Eo=[x.reshape(n1,n2,4,4) for x in Eo];oo=oo.reshape(n1,n2)
 wo=weights(flat).reshape(n1,n2)
 _,Dci,Pci=coarse(q);qo=(q+L*ell[0]+pi)%(2*pi)-pi;_,Dco,Pco=coarse(qo)
 den=(om[None,:]+oo)[:,:,None,None]
 out=np.zeros((n1,4,4,4),complex);dk=out.copy()
 for nu in range(4):
  theta=k[None,:,nu]+ell[:,None,nu]/2
  v=Gam@(np.cos(theta)[:,:,None,None]*G[nu]-1j*np.sin(theta)[:,:,None,None]*I)*np.exp(-1j*ell[:,None,nu,None,None]/2)
  dp=(Eo[0]@v@Ei[1][None]+Eo[1]@v@Ei[0][None])/den
  dK=-D@(Gam@dp)@Di[None]
  ml=pathmom_all(k,ell,nu);mr=-pathmom_var(ko,-ell,nu).conj()
  delta=np.sum((wi[None,:]*wo)[:,:,None,None]*dK+(ml*wi[None,:])[:,:,None,None]*Ki[None]+(mr*wo)[:,:,None,None]*K,axis=1)/L**3
  dk[:,nu]=delta
  out[:,nu]=(I-Pco)@Gam@(-Dco@delta@Dci)@Pci
 Ward=np.einsum('ln,lnij->lij',np.expm1(1j*ell),out)
 err=np.max(abs(Ward-Ward[0]));assert err<2e-8,err
 return out.reshape(-1,4,4),dk.reshape(-1,4,4),err

def gauge_Q(p):
 k=alias(p);qp=np.expm1(1j*p)
 f=np.prod(powB(k,J),axis=1)[:,None]*np.sum(np.exp(1j*k[:,:,None]*np.arange(L)),axis=2)
 ps=psi(k);Qr=np.array([np.diag(f[l])+qp[:,None]*ps[l,None,:] for l in range(n)])
 return Qr.transpose(1,0,2).reshape(4,4*n)/L**2
def A1(p):
 C=gaugecov_alt(p);Q=gauge_Q(p);Ar=kap*C@Q.conj().T
 K=kap*I-kap**2*Q@C@Q.conj().T
 assert np.linalg.norm(K@np.expm1(1j*p))<3e-8
 return Ar,K
def second_cov(p):
 k=alias(p);q=np.expm1(1j*k);qp=np.expm1(1j*p);ds=np.sum(abs(q)**2,axis=1);Q=gauge_Q(p);l0=idx[(0,0,0,0)]
 Gt=np.zeros((4*n,4*n),complex)
 for l in range(n):
  if ds[l]<1e-14:Gt[4*l:4*l+4,4*l:4*l+4]=(L**2/kap)*I
  else:
   K=A1((k[l]+pi)%(2*pi)-pi)[1];PL=q[l,:,None]*q[l,None,:].conj()/ds[l]
   Gt[4*l:4*l+4,4*l:4*l+4]=np.linalg.solve(K+PL,I-PL)
 dp=np.vdot(qp,qp).real
 if dp<1e-14:return Gt
 Pt=I-qp[:,None]*qp[None,:].conj()/dp;A=Pt@Q
 Gcond=Gt-Gt@A.conj().T@np.linalg.solve(I/kap+A@Gt@A.conj().T,A@Gt)
 rr=np.zeros(4*n,complex);rr[4*l0:4*l0+4]=L**2*q[l0]
 T=np.eye(4*n)-rr[:,None]@(qp.conj()[None,:]@Q)/dp
 return T@Gcond@T.conj().T+rr[:,None]*rr[None,:].conj()/(kap*dp)
def coarse2(q):
 k=alias(q);K=np.array([coarse(kk)[0] for kk in k]);Kc=np.sum(weights(k)[:,None,None]**2*K,axis=0)/L
 Dc=np.linalg.inv(I+Kc);Pc=Gam@(Dc-PM)
 return Kc,Dc,Pc
def Bminus2(q,mu=0):
 _,_,P=coarse2(q);d=np.zeros(4);d[mu]=1e-5
 dp=(coarse2(q+d)[2]-coarse2(q-d)[2])/(2*d[mu])
 return -1j*P@dp@(I-P)
def statDK(q,p,Atr):
 ell=alias(p);C,dk,e=Crows_fast(q,ell)
 return np.einsum('aij,av->vij',dk,Atr)
def C2row(q,ell):
 Atr,K1g=A1(ell);k=alias(q);ko=k+ell
 K=np.array([coarse(kk)[0] for kk in k]);Ko=np.array([coarse(kk)[0] for kk in ko]);wi=weights(k);wo=weights(ko)
 dk=np.array([statDK(kk,ell,Atr) for kk in k]).transpose(1,0,2,3)
 _,D2i,H2i=coarse2(q);qo=(q+L*ell+pi)%(2*pi)-pi;_,D2o,H2o=coarse2(qo)
 out=np.zeros((4,4,4),complex)
 for nu in range(4):
  ml=pathmom(k,ell,nu);mr=-pathmom(ko,-ell,nu).conj()
  delta=np.sum((wi*wo)[:,None,None]*dk[nu]+(ml*wi)[:,None,None]*K+(wo*mr)[:,None,None]*Ko,axis=0)/L**3
  out[nu]=(I-H2o)@Gam@(-D2o@delta@D2i)@H2i
  gen=(I-H2o)@PM@delta@PP@H2i
  assert np.max(abs(gen-out[nu]))<2e-8
 return out
def rotations():
 mats=[(np.eye(4,dtype=int),I)];seen={tuple(mats[0][0].ravel())}
 gens=[]
 for i,j in [(1,2),(1,3),(2,3)]:
  R=np.eye(4,dtype=int);R[i,i]=R[j,j]=0;R[j,i]=1;R[i,j]=-1;U=(I-G[i]@G[j])/np.sqrt(2)
  assert np.max(abs(U@G[i]@U.conj().T-G[j]))<1e-14
  gens.append((R,U))
 for R,U in mats:
  for Rg,Ug in gens:
   M=Rg@R;key=tuple(M.ravel())
   if key not in seen:seen.add(key);mats.append((M,Ug@U))
 assert len(mats)==24
 return mats
def trans(C,ell,R,U):
 out=np.zeros_like(C)
 for nu in range(4):
  mu=np.flatnonzero(R[:,nu])[0];eps=R[mu,nu]
  phase=1 if eps==1 else -np.exp(1j*ell[nu])
  out[mu]=phase*U@C[nu]@U.conj().T
 return out

def weightprime(k,mu=0):
 return 4*B(k[:,mu],L)**3*Bprime(k[:,mu],L)*np.prod(B(k[:,[j for j in range(4) if j!=mu]],L)**4,axis=1)
def pathprime_atzero(ell,nu,mu=0):
 A=powB(ell,4);Ap=4*B(ell,L)**3*Bprime(ell,L)
 den=np.expm1(1j*ell[:,nu]);ok=abs(den)>1e-12
 fac=np.zeros(len(ell),complex);fac[ok]=(A[ok,nu]-1)/den[ok]
 if nu==mu:
  fp=np.zeros(len(ell),complex);fp[ok]=Ap[ok,nu]/den[ok];fp[~ok]=1j*(L**2-1)/3
 else:fp=np.zeros(len(ell),complex)
 out=np.zeros(len(ell),complex)
 for before,w in subs[nu]:
  prod=np.prod(A[:,before],axis=1)
  out+=w*fp*prod
  if mu in before:out+=w*fac*Ap[:,mu]*np.prod(A[:,[j for j in before if j!=mu]],axis=1)
 return out
def Rm1soft(p,mu=0):
 ell=alias(p);K,D,_,om,Eout=freek(ell);Ei=[PP,PM]
 wp=weightprime(ell,mu);R0=-2j*L*G[0]
 out=np.zeros((n,4,4,4),complex)
 for nu in range(4):
  theta=ell[:,nu]/2
  v=Gam@(np.cos(theta)[:,None,None]*G[nu]-1j*np.sin(theta)[:,None,None]*I)*np.exp(-1j*ell[:,nu,None,None]/2)
  dp=(Eout[0]@v@Ei[1]+Eout[1]@v@Ei[0])/(1+om[:,None,None])
  dK=-D@(Gam@dp)@R0
  mlp=pathprime_atzero(ell,nu,mu)
  out[:,nu]=(wp[:,None,None]*dK+mlp[:,None,None]*R0)@Gam/L**4
 return out.reshape(-1,4,4)
def Km0(p,mu=0):
 ks=alias(p);K,_,_,_,_=freek(ks);w=weights(ks);wp=weightprime(ks,mu)
 return np.sum((2*w*wp)[:,None,None]*K,axis=0)@Gam/L**2
Hp=1j*Gam@G[0]/2;T=PP@Hp@PM;Fa=-T
def mapblock(p):
 _,_,H=coarse(p);R=R1soft(p);Rm=Rm1soft(p)
 Nback=-Hp@PM@R.conj().transpose(0,2,1)@PP@H
 Nmback=Hp@PM@Rm.conj().transpose(0,2,1)@PP@H
 Bfwd=H@PM@R@PP@Hp
 Bmfwd=H@PM@Rm@PP@Hp
 Bm0=H@PM@Km0(p)@PP@H
 cov=gaugecov_alt(p)
 a=2*np.einsum('ji,iab,jbc->ac',cov,Nmback,Bfwd,optimize=True)
 b=2*np.einsum('ji,iab,jbc->ac',cov,Nback,Bmfwd,optimize=True)
 c=-2*np.einsum('ji,iab,bc,jcd->ad',cov,Nback,Bm0,Bfwd,optimize=True)
 return np.array([np.vdot(Fa,W)/np.vdot(Fa,Fa) for W in [a,b,c]]),np.linalg.norm(a+b+c-(np.vdot(Fa,a+b+c)/np.vdot(Fa,Fa))*Fa)

import time
from scipy.signal import resample
from itertools import product
# fixed diagnostic L3,J6,kappa1, stationary gauge using continuum bare plus retained exact noise ages
def pgrid(N):
 return (2*pi*np.array(list(product(range(N),repeat=4)))/N+pi)%(2*pi)-pi
def stationary_bands_gauge(p,R=2,Hnoise=6):
 # p arbitrary real fundamental; output K,D,H,H'_mu0,Z_K, G diagonal
 N=len(p);v=np.zeros((N,4));vp=np.zeros_like(v);zv=np.zeros_like(v);Gdiag=np.zeros((N,4));zero=np.linalg.norm(p,axis=1)<1e-13
 # weight sinc and analytic derivative by stable formula
 for r in product(range(-R,R+1),repeat=4):
  u=p+2*pi*np.array(r);n2=np.sum(u*u,axis=1);good=n2>1e-20
  b=np.sinc(u/(2*pi));bprime=np.zeros(N)
  x=u[:,0]/2;g=abs(x)>1e-8
  bprime[g]=(x[g]*np.cos(x[g])-np.sin(x[g]))/(2*x[g]**2)
  bprime[~g]=-x[~g]/6
  w2=np.prod(b**8,axis=1);w2p=8*b[:,0]**7*bprime*np.prod(b[:,1:]**8,axis=1)
  bJ2=np.prod(b**(2*J),axis=1)
  inv=np.zeros(N);inv[good]=1/n2[good]
  v+=2*(w2*inv)[:,None]*u
  vp+=2*((w2p*inv-2*w2*u[:,0]*inv**2)[:,None]*u+(w2*inv)[:,None]*np.array([1.,0,0,0]))
  zv+=2*(w2p*inv)[:,None]*u
  Gdiag+=(bJ2*inv)[:,None]*b*b
 # exact separable propagated independent noise ages h=0..H-1, alias truncation same R
 for h in range(Hnoise):
  M=L**h;rng=np.arange(-min(R,(M-1)//2),min(R,(M-1)//2)+1)
  pp=(p[:,:,None]+2*pi*rng)/M
  # B_M = sinc(M pp/2pi)/sinc(pp/2pi), stable
  bm=np.sinc(M*pp/(2*pi))/np.sinc(pp/(2*pi))
  s0=np.sum(bm**(2*J),axis=2);s1=np.sum(bm**(2*J+2),axis=2)
  Gdiag+=np.prod(s0,axis=1)[:,None]*s1/s0/(kap*M*M)
 K=-1j*np.einsum('nm,mab->nab',v,G);Kp=-1j*np.einsum('nm,mab->nab',vp,G)
 D=(I-K)/(1+np.sum(v*v,axis=1))[:,None,None];D[zero]=0
 Di=I+K;H=PM+Gam@D # wait H=Gamma(D-PM)=GammaD+PM
 Hd=Gam@(-D@Kp@D);Hd[zero]=1j*Gam@G[0]/2
 ZK=(-1j*np.einsum('nm,mab->nab',zv,G))@Gam
 Z0=(I-H)@PM@ZK@PP@H;Z0[zero]=0
 # Gdiag at zero missing pole, never use as input for nonzero coarse p
 return K,D,Di,H,Hd,ZK,Z0,Gdiag
def gauge_K(Gd,p):
 q=np.expm1(1j*p);Gi=1/Gd;Gq=Gi*q;rr=np.sum(Gi*abs(q)**2,axis=-1)
 out=np.zeros(Gd.shape[:-1]+(4,4),complex);nz=rr>1e-20
 out[nz]=Gi[nz,:,None]*I-Gq[nz,:,None]*Gq[nz,None,:].conj()/rr[nz,None,None]
 return out
def alias_indices(N):
 # parent p=2πi/N with integer signed centered i, fine index i+N*r mod LN
 ii=np.array(list(product(range(N),repeat=4)));si=np.where(ii>=((N+1)//2),ii-N,ii)
 ind=(si[:,None,:]+N*res[None,:,:])%(L*N)
 ix=np.ravel_multi_index(ind.transpose(2,0,1),(L*N,)*4)
 # check phases
 return ix,pgrid(N), (2*pi*si[:,None,:]/N+2*pi*res[None,:,:])/L
def gauge_maps(p,k,Gfine):
 np0=len(p);q=np.expm1(1j*k);qp=np.expm1(1j*p);ds=np.sum(abs(q)**2,axis=2)
 zl=np.zeros_like(ds,dtype=bool);zl[ds<1e-20]=True
 P=I-q[:,:,:,None]*q[:,:,None,:].conj()/np.where(zl,1,ds)[:,:,None,None]
 P[zl]=I
 GammaT=(P*Gfine[:,:,None,:])@P;GammaT[zl]=0
 flat=k.reshape(-1,4)
 ff=np.prod(powB(flat,J),axis=1)[:,None]*np.sum(np.exp(1j*flat[:,:,None]*np.arange(L)),axis=2)
 ps=psi(flat).reshape(np0,n,4);ff=ff.reshape(np0,n,4)
 Q=(I*ff[:,:,:,None]+qp[:,None,:,None]*ps[:,:,None,:])/L**2
 r2=np.sum(abs(qp)**2,axis=1);zero=r2<1e-20
 Pt=I-qp[:,:,None]*qp[:,None,:].conj()/np.where(zero,1,r2)[:,None,None]
 A=Pt[:,None]@Q;GA=GammaT@A.conj().transpose(0,1,3,2)
 F=I/kap+np.sum(A@GA,axis=1);inv=np.linalg.inv(F);XT=GA@inv[:,None]
 l0=idx[(0,0,0,0)]
 rr=np.zeros((np0,n,4),complex);rr[:,l0]=L**2*q[:,l0]
 row=np.einsum('pa,plab->plb',qp.conj(),Q)/np.where(zero,1,r2)[:,None,None]
 Rphase=np.einsum('pa,pab->pb',qp.conj(),I-np.sum(Q@XT,axis=1))/np.where(zero,1,r2)[:,None]
 Ar=XT+rr[:,:,:,None]*Rphase[:,None,None,:]
 Ar[zero]=0;Ar[zero,l0]=L*I
 return Ar,GammaT,GA,inv,rr,row,r2,Q
def primitive_path(k):
 flat=k.reshape(-1,4);N=len(flat)
 w=weights(flat);wp=weightprime(flat);ms=np.empty((N,4),complex);msp=ms.copy()
 for nu in range(4):
  ms[:,nu]=pathmom_all(np.zeros((1,4)),flat,nu)[:,0]
  msp[:,nu]=pathprime_atzero(flat,nu)
 return w.reshape(k.shape[:2]),wp.reshape(k.shape[:2]),ms.reshape(k.shape[:2]+(4,)),msp.reshape(k.shape[:2]+(4,))
def target_derivs():
 U0=1j*Garray@Gmat0
 du=np.array([-.5j*Garray[j]@U0 for j in range(4)])
 for j in range(4):du[j,j]-=.5j*U0[j]
 dz=np.zeros_like(du);dz[0]-=U0@Gam/3
 for j in range(4):dz[j,0]+=1j*Garray[j]@Gmat0@Gam/3
 return du,dz
def derivative_correction(U,N,target):
 coeff=np.fft.fftn(U.reshape((N,)*4+U.shape[1:]),axes=(0,1,2,3))/N**4
 freq=np.fft.fftfreq(N)*N
 if N%2==0:freq[N//2]=0
 d=np.array([np.sum(coeff*(1j*freq.reshape((1,)*j+(N,)+(1,)*(6-j))),axis=(0,1,2,3)) for j in range(4)])
 return target-d
def cardbasis(pts,N):
 # cardinal function centered zero; periodic ratio sin(Np/2)/(N sin(p/2))
 den=N*np.sin(pts/2);num=np.sin(N*pts/2);ratio=np.ones_like(pts);ok=abs(den)>1e-12;ratio[ok]=num[ok]/den[ok]
 h=np.prod(ratio**2,axis=1)
 return np.sin(N*pts)/N*h[:,None]
def upsample(U,N,target):
 a=U.reshape((N,)*4+U.shape[1:])
 for j in range(4): a=resample(a,L*N,axis=j)
 a=a.reshape(((L*N)**4,)+U.shape[1:])
 return a+np.einsum('pi,ivjk->pvjk',cardbasis(pgrid(L*N),N),derivative_correction(U,N,target))
def solve(N,R=2,Hnoise=6,iters=12):
 t0=time.time();ix,p,k=alias_indices(N);n0=len(p);fine=pgrid(L*N)
 Kf,Df,Dif,Hf,Hpf,ZKf,Z0f,Gf=stationary_bands_gauge(fine,R,Hnoise)
 K,D,Di,H,Hp0,ZK,Z0,G=stationary_bands_gauge(p,R,Hnoise)
 print('stationary tables',N,time.time()-t0,flush=True)
 Ar,Gt,GA,inv,rr,row,r2,Q=gauge_maps(p,k,Gf[ix]);zero=r2<1e-20
 w,wp,ms,msp=primitive_path(k);Diali=Dif[ix];R0=-2j*GAMMAE if False else -2j*Gmat0
 U0=1j*Garray@Gmat0
 U=np.tile(U0,(n0,1,1,1));Z=np.zeros_like(U)
 # actual grid p0 idx zero, U0 imposed
 def forward(U,Z):
  tu,tz=target_derivs();uf=upsample(U,N,tu)[ix];zf=upsample(Z,N,tz)[ix]
  Rf=Diali[:,:,None]@uf
  R=L**-2*(w[:,:,None,None,None]*Rf+ms[:,:,:,None,None]*R0)
  Rz=L**-3*(w[:,:,None,None,None]*(Diali[:,:,None]@zf)+(wp[:,:,None,None,None]*Rf+msp[:,:,:,None,None]*R0)@Gam)
  un=D[:,None]@np.einsum('plvij,plva->paij',R,Ar,optimize=True)
  zn=D[:,None]@np.einsum('plvij,plva->paij',Rz,Ar,optimize=True)
  un[zero]=U0;zn[zero]=0
  return un,zn
 rho=np.sqrt(r2);wgt=np.where(zero,1,rho)
 for j in range(iters):
  un,zn=forward(U,Z)
  resu=np.max(np.linalg.norm((un-U).reshape(n0,-1),axis=1)/wgt);resz=np.max(np.linalg.norm((zn-Z).reshape(n0,-1),axis=1)/wgt)
  U,Z=un,zn
  print('stationary iterate',N,j,resu,resz,flush=True)
  if max(resu,resz)<1e-10:break
 # true discrete fixed map residual on own grid
 un,zn=forward(U,Z)
 print('stationary own residual',N,np.max(np.linalg.norm((un-U).reshape(n0,-1),axis=1)/wgt),np.max(np.linalg.norm((zn-Z).reshape(n0,-1),axis=1)/wgt),flush=True)
 normD=np.linalg.norm(D[:,None]@Diali,ord=2,axis=(-2,-1));normA=np.linalg.norm(Ar,ord=2,axis=(-2,-1));rhof=np.linalg.norm(np.expm1(1j*k),axis=2)
 fac=np.sum(abs(w)*normD*normA*rhof/wgt[:,None],axis=1)/L**2
 print('stationary sampled tU',N,np.max(fac),'total sec',time.time()-t0,flush=True)
 return (p,k,ix,U,Z,Ar,Gt,GA,inv,rr,row,r2,Q,w,wp,ms,msp,K,D,Di,H,Hp0,ZK,Z0,Diali,fine,Kf,Df,Dif,Hf,Hpf,ZKf,Z0f)
Garray=G.copy();Gmat0=Garray[0]


def tree_gaussian(p,k,Gf,Q):
 # actual active fixed tree slice, no Woodbury soft subtraction
 N=len(p);Aout=np.zeros((N,n,4,4),complex);covs=[]
 for j in range(N):
  U=np.exp(1j*res@k[j].T)/L**2;U4=np.kron(U,np.eye(4));W=U4.conj().T[:,active]
  Kd=np.zeros((4*n,4*n),complex);Kgs=gauge_K(Gf[j],k[j])
  for l in range(n):Kd[4*l:4*l+4,4*l:4*l+4]=Kgs[l]
  Qflat=Q[j].transpose(1,0,2).reshape(4,4*n);Qa=Qflat@W
  Hess=W.conj().T@Kd@W+kap*Qa.conj().T@Qa
  Aout[j]=(W@np.linalg.solve(Hess,kap*Qa.conj().T)).reshape(n,4,4)
  cov=W@np.linalg.solve(Hess,W.conj().T);covs.append(cov)
 return Aout,np.array(covs)

def local_targets2(h=1e-3,R=2,Hnoise=6):
 dirs=np.array([np.eye(4)[i] for i in range(4)]+[np.eye(4)[i]+np.eye(4)[j] for i in range(4) for j in range(i+1,4)])
 p=np.concatenate([h*dirs,-h*dirs]);k=(p[:,None,:]+2*pi*res[None,:,:])/L;flat=k.reshape(-1,4)
 Kf,Df,Diali,Hf,Hpf,ZKf,Z0f,Gf=stationary_bands_gauge(flat,R,Hnoise);Diali=Diali.reshape(len(p),n,4,4)
 K,D,Di,H,Hp0,ZK,Z0,G=stationary_bands_gauge(p,R,Hnoise);Ar,_,_,_,_,_,_,Q=gauge_maps(p,k,Gf.reshape(len(p),n,4));Ar,covs=tree_gaussian(p,k,Gf.reshape(len(p),n,4),Q)
 w,wp,ms,msp=primitive_path(k);tu,tz=target_derivs();U0=1j*Garray@Gmat0
 inputs=np.zeros((len(p),n,4,4,4),complex);zin=inputs.copy();l0=idx[(0,0,0,0)]
 inputs[:,l0]=U0+np.einsum('pi,ivjk->pvjk',p/L,tu);zin[:,l0]=np.einsum('pi,ivjk->pvjk',p/L,tz)
 Rf=Diali[:,:,None]@inputs
 Rraw=L**-2*(w[:,:,None,None,None]*Rf+ms[:,:,:,None,None]*(-2j*Gmat0))
 Rz=L**-3*(w[:,:,None,None,None]*(Diali[:,:,None]@zin)+(wp[:,:,None,None,None]*Rf+msp[:,:,:,None,None]*(-2j*Gmat0))@Gam)
 un=D[:,None]@np.einsum('plvij,plva->paij',Rraw,Ar,optimize=True);zn=D[:,None]@np.einsum('plvij,plva->paij',Rz,Ar,optimize=True)
 m=len(dirs);dd=(un[:m]+un[m:]-2*U0)/(h*h*(1-L**-2));zz=(zn[:m]+zn[m:])/(h*h*(1-L**-3))
 U2=np.zeros((4,4,4,4,4),complex);Z2=U2.copy()
 for i in range(4):U2[i,i]=dd[i];Z2[i,i]=zz[i]
 s=4
 for i in range(4):
  for j in range(i+1,4):
   U2[i,j]=U2[j,i]=(dd[s]-dd[i]-dd[j])/2;Z2[i,j]=Z2[j,i]=(zz[s]-zz[i]-zz[j])/2;s+=1
 return U2,Z2
def graph_block(H,ZK,Z0,R,Rz):
 Hp=1j*Gam@Gmat0/2
 C=(I-H)@PM@R@PP@Hp
 Cb=-Hp@PM@R.conj().transpose(0,1,3,2)@PP@H
 B=H@PM@R@PP@Hp;Bz=H@PM@ZK@PP@H
 Zf=(I-H)@PM@Rz@PP@Hp-Z0@B
 Zb=Hp@PM@Rz.conj().transpose(0,1,3,2)@PP@H-Cb@Bz
 return C,Cb,Zf,Zb

def primitive_tensors(pts,U2,Z2,R=2,Hnoise=6):
 N=len(pts);k=(pts[:,None,:]+2*pi*res[None,:,:])/L;flat=k.reshape(-1,4)
 Kf,Df,Diali,Hf,Hpf,ZKf,Z0f,Gf=stationary_bands_gauge(flat,R,Hnoise);Diali=Diali.reshape(N,n,4,4)
 K,D,Di,H,Hp0,ZK,Z0,G=stationary_bands_gauge(pts,R,Hnoise);Ar,Gt,GA,inv,rr,row,r2,Q=gauge_maps(pts,k,Gf.reshape(N,n,4));Ar,covs=tree_gaussian(pts,k,Gf.reshape(N,n,4),Q)
 w,wp,ms,msp=primitive_path(k);tu,tz=target_derivs();U0=1j*Garray@Gmat0
 uf=np.zeros((N,n,4,4,4),complex);zf=uf.copy();l0=idx[(0,0,0,0)];p=pts/L
 uf[:,l0]=U0+np.einsum('pi,ivjk->pvjk',p,tu)+.5*np.einsum('pi,pj,ijvkl->pvkl',p,p,U2)
 zf[:,l0]=np.einsum('pi,ivjk->pvjk',p,tz)+.5*np.einsum('pi,pj,ijvkl->pvkl',p,p,Z2)
 Rf=Diali[:,:,None]@uf;Rraw=L**-2*(w[:,:,None,None,None]*Rf+ms[:,:,:,None,None]*(-2j*Gmat0));Rz=L**-3*(w[:,:,None,None,None]*(Diali[:,:,None]@zf)+(wp[:,:,None,None,None]*Rf+msp[:,:,:,None,None]*(-2j*Gmat0))@Gam)
 T=[];UL=[];UR=[]
 for j in range(N):
  C,Cb,Zf,Zb=graph_block(H[j],ZK[j],Z0[j],Rraw[j],Rz[j]);nn=n*4
  cov=covs[j]
  def ct(A,B):return (A.reshape(nn,16).T@cov.T@B.reshape(nn,16)).reshape(4,4,4,4)
  T.append(ct(Cb,C));UL.append(ct(Zb,C));UR.append(ct(Cb,Zf))
 return np.array(T),np.array(UL),np.array(UR)
def calcjets(h=.002):
 U2,Z2=local_targets2(h=.001)
 dirs=np.array([np.eye(4)[i] for i in range(4)]+[np.eye(4)[i]+np.eye(4)[j] for i in range(4) for j in range(i+1,4)])
 T,UL,UR=primitive_tensors(np.concatenate([h*dirs,-h*dirs]),U2,Z2)
 Cnu=PP@Garray@PM/2;T0=np.einsum('nab,ncd->abcd',Cnu,Cnu)/kap
 U0=(UL[:4]+UL[10:14]).mean(0)/2;V0=(UR[:4]+UR[10:14]).mean(0)/2
 # odd/even derivatives and analytic harmonic T0
 T1=(T[:4]-T[10:14])/(2*h);Tdiag=(T[:10]+T[10:]-2*T0)/(h*h);T2=np.zeros((4,4,4,4,4,4),complex)
 for i in range(4):T2[i,i]=Tdiag[i]
 m=4
 for i in range(4):
  for j in range(i+1,4):T2[i,j]=T2[j,i]=(Tdiag[m]-Tdiag[i]-Tdiag[j])/2;m+=1
 U1=(UL[:4]-UL[10:14])/(2*h);V1=(UR[:4]-UR[10:14])/(2*h)
 print('JET h',h,'T0 diff',np.max(np.abs((T[:4]+T[10:14])/2-T0)),'T1',np.linalg.norm(T1),'T2',np.linalg.norm(T2),'U0',np.linalg.norm(U0),np.linalg.norm(V0),'U1',np.linalg.norm(U1),np.linalg.norm(V1),flush=True)
 return (T0,T1,T2,U0,U1,V0,V1)
aa=calcjets(.005);bb=calcjets(.001)
for j in range(7):print('jet compare',j,np.linalg.norm(aa[j]-bb[j]),flush=True)

def t00(x):return np.einsum('...abcd,be,fc->...aefd',x,PM,PP)
print('T2 projected compare',np.linalg.norm(t00(aa[2])-t00(bb[2])),np.linalg.norm(t00(aa[2])),np.linalg.norm(t00(bb[2])))
print('T1 projected vanish',np.linalg.norm(t00(aa[1])),np.linalg.norm(t00(bb[1])))
print('U1 projected',np.linalg.norm(t00(aa[4])),np.linalg.norm(t00(bb[4])),np.linalg.norm(t00(aa[4])-t00(bb[4])))

print('T2 per direction difference',np.round(np.linalg.norm((aa[2]-bb[2]).reshape(4,4,-1),axis=2),6))
print('T2 bb norms',np.round(np.linalg.norm(bb[2].reshape(4,4,-1),axis=2),6))

def actual_B_integral(pts,jets,R=1,bsize=256):
 T0,T1,T2,U0,U1,V0,V1=jets;e=0;gammae=Garray[e];Tref=PP@(1j*Gam@gammae/2)@PM;Fa=-Tref;Bplus=1j*Tref
 # projected tensors on outer indices, reduce to 4x4
 def pr(t,F):return np.einsum('ad,...abcd->...bc',F.conj(),t)/np.vdot(F,F)
 Ps=[(pr(T0,F),pr(T1,F),pr(T2,F)) for F in (Bplus,Fa)];UU=pr(U1,Fa);VV=pr(V1,Fa)
 outall=[]
 for j in range(0,len(pts),bsize):
  p=pts[j:j+bsize];K,D,Di,H,Hp0,ZK,Z0,G=stationary_bands_gauge(p,2,0)
  X=PM@K@PP;S0=PM@ZK@Gam@PP;Xt=X.conj().transpose(0,2,1);V=PM-Xt;Ri=np.linalg.inv(I+X@Xt);Ec=V@Ri;B0=Xt@Ri;Hplus=PP@H
  BM=-1j*H@Hp0@(I-H);M=(PP+X)@PP;Mp=(I-M)@Z0@M
  accum=np.zeros((len(p),7),complex)
  for r in product(range(-R,R+1),repeat=4):
   u=p+2*pi*np.array(r);s=np.sum(u*u,axis=1);b=np.sinc(u/(2*pi));w=np.prod(b**4,axis=1);x=u[:,0]/2
   bp=(x*np.cos(x)-np.sin(x))/(2*x*x);wp=4*b[:,0]**3*bp*np.prod(b[:,1:]**4,axis=1)
   Xu=PM@(-2j*np.einsum('nm,mab->nab',u,Garray)/s[:,None,None])@PP
   w=w[:,None,None];wp=wp[:,None,None];ss=s[:,None,None];ue=u[:,0,None,None]
   E0=-w*Ec@Xu;F0=w*Xu@Hplus;E1=w*Ec@PM;F1=w*PP@Hplus
   E2=-ss*E0/6;F2=-ss*F0/6
   De0=-Ec@(wp*Xu-w*S0@B0@Xu);Df0=Xu@(wp*Hplus-w*B0@S0@Hplus)
   De1=Ec@(wp*PM-w*S0@B0@PM);Df1=PP@(wp*Hplus-w*B0@S0@Hplus)
   De2=-ss*De0/6+(ue/3)*w*Ec@Xu;Df2=-ss*Df0/6-(ue/3)*w*Xu@Hplus
   Er=[E0,E1,E2];Fr=[F0,F1,F2];Dr=[De0,De1,De2];Vr=[Df0,Df1,Df2]
   def scalar(t,m):return np.einsum('bc,nbc->n',t,m) if t.ndim==2 else np.einsum('nbc,nbc->n',t,m)
   def contract(F,E,B,ptype):
    P0,P1,P2=Ps[ptype];q1=np.einsum('ni,ibc->nbc',u,P1);q2=.5*np.einsum('ni,nj,ijbc->nbc',u,u,P2)
    t0=scalar(P0,F[2]@B@E[0]+F[1]@B@E[1]+F[0]@B@E[2])
    t1=scalar(q1,F[1]@B@E[0]+F[0]@B@E[1]);t2=scalar(q2,F[0]@B@E[0]);return t0,t1,t2
   a=contract(Fr,Er,BM,0);b=contract(Fr,Dr,M,1);c=contract(Vr,Er,M,1);d=contract(Fr,Er,Mp,1)
   accum[:,0]+=-sum(a);accum[:,1]+=sum(b);accum[:,2]+=sum(c);accum[:,3]+=sum(d)
   accum[:,4]+=scalar(np.einsum('ni,ibc->nbc',u,UU),F0@M@E0)
   accum[:,5]+=scalar(np.einsum('ni,ibc->nbc',u,VV),F0@M@E0)
   accum[:,6]+=-a[2]+b[2]+c[2]+d[2] # isolate T'' sensitivity
  outall.append(2*accum)
 vals=np.concatenate(outall);print('actual jet integrated B',len(pts),'terms',np.mean(vals,axis=0),'sum',np.mean(np.sum(vals[:,:6],axis=1)),'imagmax',np.max(abs(vals.imag)),flush=True)
for N in [6,8,12]:
 pts=2*pi*(np.array(list(product(range(N),repeat=4)))+.5)/N-pi
 for j,jet in enumerate([aa,bb]):
  if N>6 and j==0:continue
  actual_B_integral(pts,jet)

```

## check_np_axial_age_native_D2.py
```python
import numpy as np,itertools as it,runpy,math,sys
from math import pi
G=np.array([[[0,0,0,-1j],[0,0,-1j,0],[0,1j,0,0],[1j,0,0,0]],[[0,0,0,-1],[0,0,1,0],[0,1,0,0],[-1,0,0,0]],[[0,0,-1j,0],[0,0,0,1j],[1j,0,0,0],[0,-1j,0,0]],[[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]]],complex)
I=np.eye(4,dtype=complex);Gam=np.diag([1,1,-1,-1]).astype(complex)
assert np.max(abs(Gam-G[0]@G[1]@G[2]@G[3]))==0
def spec(k):
 w=3-np.sum(np.cos(k),axis=-1); v=np.sin(k)
 h=Gam@(w[:,None,None]*I+1j*np.einsum('nm,mab->nab',v,G))
 e=np.sqrt(w*w+np.sum(v*v,axis=-1))
 s=h/e[:,None,None]
 return e,[(I-s)/2,(I+s)/2]
PP=(I+Gam)/2;PM=(I-Gam)/2
L=3;J=6;kap=1.;n=L**4;patch=(2*J+6)*L;patch+=1-patch%2
res=np.array(list(it.product(range(-(L-1)//2,(L+1)//2),repeat=4))); assert len(res)==n
idx={tuple(r):i for i,r in enumerate(res)}
tree=[]
for r in res:
 nz=np.flatnonzero(r)
 if not len(nz):continue
 mu=(nz[-1] if len(sys.argv)>3 and sys.argv[3]=='reverse' else nz[0]);a=r.copy()
 if a[mu]>0:a[mu]-=1
 tree.append(4*idx[tuple(a)]+mu)
active=np.array([i for i in range(4*n) if i not in tree]);assert len(active)==3*n+1
subs={mu:[(tuple(j for j in range(4) if j!=mu and mask>>sum(i!=mu for i in range(j))&1),math.factorial(mask.bit_count())*math.factorial(3-mask.bit_count())/24) for mask in range(8)] for mu in range(4)}
def B(t,M):
 r=np.arange(-(M-1)//2,(M+1)//2);return np.mean(np.exp(1j*t[...,None]*r),axis=-1)
def Bprime(t,M):
 r=np.arange(-(M-1)//2,(M+1)//2);return np.mean(1j*r*np.exp(1j*t[...,None]*r),axis=-1)
def powB(t,j):return B(t,L)**j
def weights(k):return np.prod(powB(k,4),axis=-1)
def pathmom(k,ell,mu):
 # fine spin momentum k array, gauge ell one vector; root-to-end coordinate path derivative
 A=powB(k+ell,4);Z=powB(k,4);den=np.expm1(1j*ell[mu])
 if abs(den)<1e-12:fac=4*B(k[:,mu],L)**3*Bprime(k[:,mu],L)/1j
 else:fac=(A[:,mu]-Z[:,mu])/den
 out=np.zeros(len(k),complex)
 for before,w in subs[mu]:
  after=tuple(i for i in range(4) if i!=mu and i not in before)
  out+=w*np.prod(A[:,before],axis=1)*np.prod(Z[:,after],axis=1)
 return fac*out
def psi(k):
 U=B(k,patch);W=powB(k,J)
 out=np.zeros((len(k),4),complex)
 for mu in range(4):
  den=np.expm1(1j*k[:,mu]);good=abs(den)>1e-12
  a=np.zeros(len(k),complex);b=a.copy();a[good]=(U[good,mu]-1)/den[good];b[good]=(U[good,mu]-W[good,mu])/den[good]
  for before,w in subs[mu]:
   after=tuple(i for i in range(4) if i!=mu and i not in before)
   fac=np.prod(U[:,before],axis=1);out[:,mu]+=w*fac*(-a+b*np.prod(W[:,after],axis=1))
 return out
def alias(q):return (q+2*pi*res)/L
def gaugecov(p):
 k=alias(p);q=np.expm1(1j*k);qp=np.expm1(1j*p)
 f=np.prod(powB(k,J),axis=1)[:,None]*np.sum(np.exp(1j*k[:,:,None]*np.arange(L)),axis=2)
 ps=psi(k);Qr=np.zeros((n,4,4),complex)
 for l in range(n):Qr[l]=np.diag(f[l])+qp[:,None]*ps[l,None,:]
 e=np.max(abs(np.einsum('lmn,ln->lm',Qr,q)-qp[None,:]))
 assert e<3e-10,e
 U=np.exp(1j*res@k.T)/L**2
 U4=np.kron(U,np.eye(4));K=np.zeros((4*n,4*n),complex)
 for l in range(n):K[4*l:4*l+4,4*l:4*l+4]=np.vdot(q[l],q[l])*I-q[l,:,None]*q[l,None,:].conj()
 Qflat=Qr.transpose(1,0,2).reshape(4,4*n)/L**2
 Qres=Qflat@U4.conj().T
 Hess=(U4@K@U4.conj().T+kap*Qres.conj().T@Qres)[np.ix_(active,active)]
 ev=np.linalg.eigvalsh(Hess);assert ev[0]>1e-8,ev[0]
 # covariance alias alpha=U* active a_res
 W=U4.conj().T[:,active]
 C=W@np.linalg.solve(Hess,W.conj().T)
 return C,ev[0],e
def freek(k):
 om,E=spec(k);P=E[1]
 D=PM+Gam@P;Di=np.linalg.inv(D)
 return Di-I,Di,P,om,E
def coarse(q):
 k=alias(q);K,_,_,_,_=freek(k)
 Kc=np.sum(weights(k)[:,None,None]**2*K,axis=0)/L
 Dc=np.linalg.inv(I+Kc);Pc=Gam@(Dc-PM)
 assert np.max(abs(Pc-Pc.conj().T))<2e-9 and np.max(abs(Pc@Pc-Pc))<2e-9
 return Kc,Dc,Pc
def Bminus(q,mu=0):
 _,_,P=coarse(q);d=np.zeros(4);d[mu]=1e-5
 dp=(coarse(q+d)[2]-coarse(q-d)[2])/(2*d[mu])
 return -1j*P@dp@(I-P)
def Crows(q,elllist):
 # linear coarse graph response arrays for q -> q + L ell (all ell share coarse momentum mod 2pi)
 k=alias(q);K,Di,Pin,om,Ein=freek(k);wi=weights(k)
 _,Dci,Pci=coarse(q);qo=(q+L*elllist[0]+pi)%(2*pi)-pi
 _,Dco,Pco=coarse(qo)
 out=np.zeros((len(elllist),4,4,4),complex)
 for l,ell in enumerate(elllist):
  ko=k+ell;Ko,Doi,Pout,oo,Eout=freek(ko);wo=weights(ko);den=(om+oo)[:,None,None]
  for nu in range(4):
   theta=k[:,nu]+ell[nu]/2
   v=Gam@(np.cos(theta)[:,None,None]*G[nu]-1j*np.sin(theta)[:,None,None]*I)*np.exp(-1j*ell[nu]/2)
   dp=(Eout[0]@v@Ein[1]+Eout[1]@v@Ein[0])/den
   dK=-Doi@(Gam@dp)@Di
   ml=pathmom(k,ell,nu);mr=-pathmom(ko,-ell,nu).conj()
   delta=np.sum((wo*wi)[:,None,None]*dK+(ml*wi)[:,None,None]*K+(wo*mr)[:,None,None]*Ko,axis=0)/L**3
   out[l,nu]=(I-Pco)@Gam@(-Dco@delta@Dci)@Pci
 # check linear fine gauge gradient projects to root only: output C_q δg at each ell same after q(p) contraction
 dg=np.expm1(1j*elllist)
 Ward=np.einsum('ln,lnij->lij',dg,out)
 err=np.max(abs(Ward-Ward[0]))
 assert err<2e-8,err
 return out.reshape(-1,4,4),err
def gaugecov_alt(p):
 k=alias(p);q=np.expm1(1j*k);qp=np.expm1(1j*p);ds=np.sum(abs(q)**2,axis=1)
 f=np.prod(powB(k,J),axis=1)[:,None]*np.sum(np.exp(1j*k[:,:,None]*np.arange(L)),axis=2)
 ps=psi(k);Qr=np.zeros((n,4,4),complex)
 for l in range(n):Qr[l]=np.diag(f[l])+qp[:,None]*ps[l,None,:]
 Q=Qr.transpose(1,0,2).reshape(4,4*n)/L**2
 Gt=np.zeros((4*n,4*n),complex);l0=idx[(0,0,0,0)]
 for l in range(n):
  if ds[l]<1e-14:Gt[4*l:4*l+4,4*l:4*l+4]=(L**2/kap)*I
  else:Gt[4*l:4*l+4,4*l:4*l+4]=(I-q[l,:,None]*q[l,None,:].conj()/ds[l])/ds[l]
 dp=np.vdot(qp,qp).real
 if dp<1e-14:return Gt
 Pt=I-qp[:,None]*qp[None,:].conj()/dp
 A=Pt@Q
 Gcond=Gt-Gt@A.conj().T@np.linalg.solve(I/kap+A@Gt@A.conj().T,A@Gt)
 rr=np.zeros(4*n,complex);rr[4*l0:4*l0+4]=L**2*q[l0]
 T=np.eye(4*n)-rr[:,None]@(qp.conj()[None,:]@Q)/dp
 C=T@Gcond@T.conj().T+rr[:,None]*rr[None,:].conj()/(kap*dp)
 return C

def pathmom_all(k,ell,mu):
 # arrays (gauge aliases, incoming fermion aliases)
 A=powB(k[None,:,:]+ell[:,None,:],4)
 Z=powB(k,4)[None,:,:]
 den=np.expm1(1j*ell[:,mu])[:,None]
 d=4*B(k[:,mu],L)**3*Bprime(k[:,mu],L)/1j
 fac=np.zeros((len(ell),len(k)),complex)
 good=abs(den[:,0])>1e-12
 fac[good]=(A[good,:,mu]-Z[:,:,mu])/den[good]
 fac[~good]=d
 out=np.zeros_like(fac)
 for before,w in subs[mu]:
  after=tuple(i for i in range(4) if i!=mu and i not in before)
  out+=w*np.prod(A[:,:,before],axis=2)*np.prod(Z[:,:,after],axis=2)
 return fac*out
def pathmom_var(k0,ell,mu):
 # k0(l,k) varies with gauge alias; ell(l) accordingly
 A=powB(k0+ell[:,None,:],4);Z=powB(k0,4)
 den=np.expm1(1j*ell[:,mu])[:,None];d=4*B(k0[:,:,mu],L)**3*Bprime(k0[:,:,mu],L)/1j
 fac=np.zeros((len(ell),k0.shape[1]),complex);good=abs(den[:,0])>1e-12
 fac[good]=(A[good,:,mu]-Z[good,:,mu])/den[good]
 fac[~good]=d[~good]
 out=np.zeros_like(fac)
 for before,w in subs[mu]:
  after=tuple(i for i in range(4) if i!=mu and i not in before)
  out+=w*np.prod(A[:,:,before],axis=2)*np.prod(Z[:,:,after],axis=2)
 return fac*out
def Crows_fast(q,ell):
 k=alias(q);Ki,Di,_,om,Ei=freek(k);wi=weights(k)
 ko=k[None,:,:]+ell[:,None,:];flat=ko.reshape(-1,4)
 K,D,_,oo,Eo=freek(flat);n1,n2=ko.shape[:2]
 K=K.reshape(n1,n2,4,4);D=D.reshape(n1,n2,4,4);Eo=[x.reshape(n1,n2,4,4) for x in Eo];oo=oo.reshape(n1,n2)
 wo=weights(flat).reshape(n1,n2)
 _,Dci,Pci=coarse(q);qo=(q+L*ell[0]+pi)%(2*pi)-pi;_,Dco,Pco=coarse(qo)
 den=(om[None,:]+oo)[:,:,None,None]
 out=np.zeros((n1,4,4,4),complex);dk=out.copy()
 for nu in range(4):
  theta=k[None,:,nu]+ell[:,None,nu]/2
  v=Gam@(np.cos(theta)[:,:,None,None]*G[nu]-1j*np.sin(theta)[:,:,None,None]*I)*np.exp(-1j*ell[:,None,nu,None,None]/2)
  dp=(Eo[0]@v@Ei[1][None]+Eo[1]@v@Ei[0][None])/den
  dK=-D@(Gam@dp)@Di[None]
  ml=pathmom_all(k,ell,nu);mr=-pathmom_var(ko,-ell,nu).conj()
  delta=np.sum((wi[None,:]*wo)[:,:,None,None]*dK+(ml*wi[None,:])[:,:,None,None]*Ki[None]+(mr*wo)[:,:,None,None]*K,axis=1)/L**3
  dk[:,nu]=delta
  out[:,nu]=(I-Pco)@Gam@(-Dco@delta@Dci)@Pci
 Ward=np.einsum('ln,lnij->lij',np.expm1(1j*ell),out)
 err=np.max(abs(Ward-Ward[0]));assert err<2e-8,err
 return out.reshape(-1,4,4),dk.reshape(-1,4,4),err

def gauge_Q(p):
 k=alias(p);qp=np.expm1(1j*p)
 f=np.prod(powB(k,J),axis=1)[:,None]*np.sum(np.exp(1j*k[:,:,None]*np.arange(L)),axis=2)
 ps=psi(k);Qr=np.array([np.diag(f[l])+qp[:,None]*ps[l,None,:] for l in range(n)])
 return Qr.transpose(1,0,2).reshape(4,4*n)/L**2
def A1(p):
 C=gaugecov_alt(p);Q=gauge_Q(p);Ar=kap*C@Q.conj().T
 K=kap*I-kap**2*Q@C@Q.conj().T
 assert np.linalg.norm(K@np.expm1(1j*p))<3e-8
 return Ar,K
def second_cov(p):
 k=alias(p);q=np.expm1(1j*k);qp=np.expm1(1j*p);ds=np.sum(abs(q)**2,axis=1);Q=gauge_Q(p);l0=idx[(0,0,0,0)]
 Gt=np.zeros((4*n,4*n),complex)
 for l in range(n):
  if ds[l]<1e-14:Gt[4*l:4*l+4,4*l:4*l+4]=(L**2/kap)*I
  else:
   K=A1((k[l]+pi)%(2*pi)-pi)[1];PL=q[l,:,None]*q[l,None,:].conj()/ds[l]
   Gt[4*l:4*l+4,4*l:4*l+4]=np.linalg.solve(K+PL,I-PL)
 dp=np.vdot(qp,qp).real
 if dp<1e-14:return Gt
 Pt=I-qp[:,None]*qp[None,:].conj()/dp;A=Pt@Q
 Gcond=Gt-Gt@A.conj().T@np.linalg.solve(I/kap+A@Gt@A.conj().T,A@Gt)
 rr=np.zeros(4*n,complex);rr[4*l0:4*l0+4]=L**2*q[l0]
 T=np.eye(4*n)-rr[:,None]@(qp.conj()[None,:]@Q)/dp
 return T@Gcond@T.conj().T+rr[:,None]*rr[None,:].conj()/(kap*dp)
def coarse2(q):
 k=alias(q);K=np.array([coarse(kk)[0] for kk in k]);Kc=np.sum(weights(k)[:,None,None]**2*K,axis=0)/L
 Dc=np.linalg.inv(I+Kc);Pc=Gam@(Dc-PM)
 return Kc,Dc,Pc
def Bminus2(q,mu=0):
 _,_,P=coarse2(q);d=np.zeros(4);d[mu]=1e-5
 dp=(coarse2(q+d)[2]-coarse2(q-d)[2])/(2*d[mu])
 return -1j*P@dp@(I-P)
def statDK(q,p,Atr):
 ell=alias(p);C,dk,e=Crows_fast(q,ell)
 return np.einsum('aij,av->vij',dk,Atr)
def C2row(q,ell):
 Atr,K1g=A1(ell);k=alias(q);ko=k+ell
 K=np.array([coarse(kk)[0] for kk in k]);Ko=np.array([coarse(kk)[0] for kk in ko]);wi=weights(k);wo=weights(ko)
 dk=np.array([statDK(kk,ell,Atr) for kk in k]).transpose(1,0,2,3)
 _,D2i,H2i=coarse2(q);qo=(q+L*ell+pi)%(2*pi)-pi;_,D2o,H2o=coarse2(qo)
 out=np.zeros((4,4,4),complex)
 for nu in range(4):
  ml=pathmom(k,ell,nu);mr=-pathmom(ko,-ell,nu).conj()
  delta=np.sum((wi*wo)[:,None,None]*dk[nu]+(ml*wi)[:,None,None]*K+(wo*mr)[:,None,None]*Ko,axis=0)/L**3
  out[nu]=(I-H2o)@Gam@(-D2o@delta@D2i)@H2i
  gen=(I-H2o)@PM@delta@PP@H2i
  assert np.max(abs(gen-out[nu]))<2e-8
 return out
def rotations():
 mats=[(np.eye(4,dtype=int),I)];seen={tuple(mats[0][0].ravel())}
 gens=[]
 for i,j in [(1,2),(1,3),(2,3)]:
  R=np.eye(4,dtype=int);R[i,i]=R[j,j]=0;R[j,i]=1;R[i,j]=-1;U=(I-G[i]@G[j])/np.sqrt(2)
  assert np.max(abs(U@G[i]@U.conj().T-G[j]))<1e-14
  gens.append((R,U))
 for R,U in mats:
  for Rg,Ug in gens:
   M=Rg@R;key=tuple(M.ravel())
   if key not in seen:seen.add(key);mats.append((M,Ug@U))
 assert len(mats)==24
 return mats
def trans(C,ell,R,U):
 out=np.zeros_like(C)
 for nu in range(4):
  mu=np.flatnonzero(R[:,nu])[0];eps=R[mu,nu]
  phase=1 if eps==1 else -np.exp(1j*ell[nu])
  out[mu]=phase*U@C[nu]@U.conj().T
 return out

def weightprime(k,mu=0):
 return 4*B(k[:,mu],L)**3*Bprime(k[:,mu],L)*np.prod(B(k[:,[j for j in range(4) if j!=mu]],L)**4,axis=1)
def pathprime_atzero(ell,nu,mu=0):
 A=powB(ell,4);Ap=4*B(ell,L)**3*Bprime(ell,L)
 den=np.expm1(1j*ell[:,nu]);ok=abs(den)>1e-12
 fac=np.zeros(len(ell),complex);fac[ok]=(A[ok,nu]-1)/den[ok]
 if nu==mu:
  fp=np.zeros(len(ell),complex);fp[ok]=Ap[ok,nu]/den[ok];fp[~ok]=1j*(L**2-1)/3
 else:fp=np.zeros(len(ell),complex)
 out=np.zeros(len(ell),complex)
 for before,w in subs[nu]:
  prod=np.prod(A[:,before],axis=1)
  out+=w*fp*prod
  if mu in before:out+=w*fac*Ap[:,mu]*np.prod(A[:,[j for j in before if j!=mu]],axis=1)
 return out
def Rm1soft(p,mu=0):
 ell=alias(p);K,D,_,om,Eout=freek(ell);Ei=[PP,PM]
 wp=weightprime(ell,mu);R0=-2j*L*G[0]
 out=np.zeros((n,4,4,4),complex)
 for nu in range(4):
  theta=ell[:,nu]/2
  v=Gam@(np.cos(theta)[:,None,None]*G[nu]-1j*np.sin(theta)[:,None,None]*I)*np.exp(-1j*ell[:,nu,None,None]/2)
  dp=(Eout[0]@v@Ei[1]+Eout[1]@v@Ei[0])/(1+om[:,None,None])
  dK=-D@(Gam@dp)@R0
  mlp=pathprime_atzero(ell,nu,mu)
  out[:,nu]=(wp[:,None,None]*dK+mlp[:,None,None]*R0)@Gam/L**4
 return out.reshape(-1,4,4)
def Km0(p,mu=0):
 ks=alias(p);K,_,_,_,_=freek(ks);w=weights(ks);wp=weightprime(ks,mu)
 return np.sum((2*w*wp)[:,None,None]*K,axis=0)@Gam/L**2
Hp=1j*Gam@G[0]/2;T=PP@Hp@PM;Fa=-T
def mapblock(p):
 _,_,H=coarse(p);R=R1soft(p);Rm=Rm1soft(p)
 Nback=-Hp@PM@R.conj().transpose(0,2,1)@PP@H
 Nmback=Hp@PM@Rm.conj().transpose(0,2,1)@PP@H
 Bfwd=H@PM@R@PP@Hp
 Bmfwd=H@PM@Rm@PP@Hp
 Bm0=H@PM@Km0(p)@PP@H
 cov=gaugecov_alt(p)
 a=2*np.einsum('ji,iab,jbc->ac',cov,Nmback,Bfwd,optimize=True)
 b=2*np.einsum('ji,iab,jbc->ac',cov,Nback,Bmfwd,optimize=True)
 c=-2*np.einsum('ji,iab,bc,jcd->ad',cov,Nback,Bm0,Bfwd,optimize=True)
 return np.array([np.vdot(Fa,W)/np.vdot(Fa,Fa) for W in [a,b,c]]),np.linalg.norm(a+b+c-(np.vdot(Fa,a+b+c)/np.vdot(Fa,Fa))*Fa)

import time
from scipy.signal import resample
from itertools import product
# fixed diagnostic L3,J6,kappa1, stationary gauge using continuum bare plus retained exact noise ages
def pgrid(N):
 return (2*pi*np.array(list(product(range(N),repeat=4)))/N+pi)%(2*pi)-pi
def stationary_bands_gauge(p,R=2,Hnoise=6):
 # p arbitrary real fundamental; output K,D,H,H'_mu0,Z_K, G diagonal
 N=len(p);v=np.zeros((N,4));vp=np.zeros_like(v);zv=np.zeros_like(v);Gdiag=np.zeros((N,4));zero=np.linalg.norm(p,axis=1)<1e-13
 # weight sinc and analytic derivative by stable formula
 for r in product(range(-R,R+1),repeat=4):
  u=p+2*pi*np.array(r);n2=np.sum(u*u,axis=1);good=n2>1e-20
  b=np.sinc(u/(2*pi));bprime=np.zeros(N)
  x=u[:,0]/2;g=abs(x)>1e-8
  bprime[g]=(x[g]*np.cos(x[g])-np.sin(x[g]))/(2*x[g]**2)
  bprime[~g]=-x[~g]/6
  w2=np.prod(b**8,axis=1);w2p=8*b[:,0]**7*bprime*np.prod(b[:,1:]**8,axis=1)
  bJ2=np.prod(b**(2*J),axis=1)
  inv=np.zeros(N);inv[good]=1/n2[good]
  v+=2*(w2*inv)[:,None]*u
  vp+=2*((w2p*inv-2*w2*u[:,0]*inv**2)[:,None]*u+(w2*inv)[:,None]*np.array([1.,0,0,0]))
  zv+=2*(w2p*inv)[:,None]*u
  Gdiag+=(bJ2*inv)[:,None]*b*b
 # exact separable propagated independent noise ages h=0..H-1, alias truncation same R
 for h in range(Hnoise):
  M=L**h;rng=np.arange(-min(R,(M-1)//2),min(R,(M-1)//2)+1)
  pp=(p[:,:,None]+2*pi*rng)/M
  # B_M = sinc(M pp/2pi)/sinc(pp/2pi), stable
  bm=np.sinc(M*pp/(2*pi))/np.sinc(pp/(2*pi))
  s0=np.sum(bm**(2*J),axis=2);s1=np.sum(bm**(2*J+2),axis=2)
  Gdiag+=np.prod(s0,axis=1)[:,None]*s1/s0/(kap*M*M)
 K=-1j*np.einsum('nm,mab->nab',v,G);Kp=-1j*np.einsum('nm,mab->nab',vp,G)
 D=(I-K)/(1+np.sum(v*v,axis=1))[:,None,None];D[zero]=0
 Di=I+K;H=PM+Gam@D # wait H=Gamma(D-PM)=GammaD+PM
 Hd=Gam@(-D@Kp@D);Hd[zero]=1j*Gam@G[0]/2
 ZK=(-1j*np.einsum('nm,mab->nab',zv,G))@Gam
 Z0=(I-H)@PM@ZK@PP@H;Z0[zero]=0
 # Gdiag at zero missing pole, never use as input for nonzero coarse p
 return K,D,Di,H,Hd,ZK,Z0,Gdiag
def gauge_K(Gd,p):
 q=np.expm1(1j*p);Gi=1/Gd;Gq=Gi*q;rr=np.sum(Gi*abs(q)**2,axis=-1)
 out=np.zeros(Gd.shape[:-1]+(4,4),complex);nz=rr>1e-20
 out[nz]=Gi[nz,:,None]*I-Gq[nz,:,None]*Gq[nz,None,:].conj()/rr[nz,None,None]
 return out
def alias_indices(N):
 # parent p=2πi/N with integer signed centered i, fine index i+N*r mod LN
 ii=np.array(list(product(range(N),repeat=4)));si=np.where(ii>=((N+1)//2),ii-N,ii)
 ind=(si[:,None,:]+N*res[None,:,:])%(L*N)
 ix=np.ravel_multi_index(ind.transpose(2,0,1),(L*N,)*4)
 # check phases
 return ix,pgrid(N), (2*pi*si[:,None,:]/N+2*pi*res[None,:,:])/L
def gauge_maps(p,k,Gfine):
 np0=len(p);q=np.expm1(1j*k);qp=np.expm1(1j*p);ds=np.sum(abs(q)**2,axis=2)
 zl=np.zeros_like(ds,dtype=bool);zl[ds<1e-20]=True
 P=I-q[:,:,:,None]*q[:,:,None,:].conj()/np.where(zl,1,ds)[:,:,None,None]
 P[zl]=I
 GammaT=(P*Gfine[:,:,None,:])@P;GammaT[zl]=0
 flat=k.reshape(-1,4)
 ff=np.prod(powB(flat,J),axis=1)[:,None]*np.sum(np.exp(1j*flat[:,:,None]*np.arange(L)),axis=2)
 ps=psi(flat).reshape(np0,n,4);ff=ff.reshape(np0,n,4)
 Q=(I*ff[:,:,:,None]+qp[:,None,:,None]*ps[:,:,None,:])/L**2
 r2=np.sum(abs(qp)**2,axis=1);zero=r2<1e-20
 Pt=I-qp[:,:,None]*qp[:,None,:].conj()/np.where(zero,1,r2)[:,None,None]
 A=Pt[:,None]@Q;GA=GammaT@A.conj().transpose(0,1,3,2)
 F=I/kap+np.sum(A@GA,axis=1);inv=np.linalg.inv(F);XT=GA@inv[:,None]
 l0=idx[(0,0,0,0)]
 rr=np.zeros((np0,n,4),complex);rr[:,l0]=L**2*q[:,l0]
 row=np.einsum('pa,plab->plb',qp.conj(),Q)/np.where(zero,1,r2)[:,None,None]
 Rphase=np.einsum('pa,pab->pb',qp.conj(),I-np.sum(Q@XT,axis=1))/np.where(zero,1,r2)[:,None]
 Ar=XT+rr[:,:,:,None]*Rphase[:,None,None,:]
 Ar[zero]=0;Ar[zero,l0]=L*I
 return Ar,GammaT,GA,inv,rr,row,r2,Q
def primitive_path(k):
 flat=k.reshape(-1,4);N=len(flat)
 w=weights(flat);wp=weightprime(flat);ms=np.empty((N,4),complex);msp=ms.copy()
 for nu in range(4):
  ms[:,nu]=pathmom_all(np.zeros((1,4)),flat,nu)[:,0]
  msp[:,nu]=pathprime_atzero(flat,nu)
 return w.reshape(k.shape[:2]),wp.reshape(k.shape[:2]),ms.reshape(k.shape[:2]+(4,)),msp.reshape(k.shape[:2]+(4,))
def target_derivs():
 U0=1j*Garray@Gmat0
 du=np.array([-.5j*Garray[j]@U0 for j in range(4)])
 for j in range(4):du[j,j]-=.5j*U0[j]
 dz=np.zeros_like(du);dz[0]-=U0@Gam/3
 for j in range(4):dz[j,0]+=1j*Garray[j]@Gmat0@Gam/3
 return du,dz
def derivative_correction(U,N,target):
 coeff=np.fft.fftn(U.reshape((N,)*4+U.shape[1:]),axes=(0,1,2,3))/N**4
 freq=np.fft.fftfreq(N)*N
 if N%2==0:freq[N//2]=0
 d=np.array([np.sum(coeff*(1j*freq.reshape((1,)*j+(N,)+(1,)*(6-j))),axis=(0,1,2,3)) for j in range(4)])
 return target-d
def cardbasis(pts,N):
 # cardinal function centered zero; periodic ratio sin(Np/2)/(N sin(p/2))
 den=N*np.sin(pts/2);num=np.sin(N*pts/2);ratio=np.ones_like(pts);ok=abs(den)>1e-12;ratio[ok]=num[ok]/den[ok]
 h=np.prod(ratio**2,axis=1)
 return np.sin(N*pts)/N*h[:,None]
def upsample(U,N,target):
 a=U.reshape((N,)*4+U.shape[1:])
 for j in range(4): a=resample(a,L*N,axis=j)
 a=a.reshape(((L*N)**4,)+U.shape[1:])
 return a+np.einsum('pi,ivjk->pvjk',cardbasis(pgrid(L*N),N),derivative_correction(U,N,target))
def solve(N,R=2,Hnoise=6,iters=12):
 t0=time.time();ix,p,k=alias_indices(N);n0=len(p);fine=pgrid(L*N)
 Kf,Df,Dif,Hf,Hpf,ZKf,Z0f,Gf=stationary_bands_gauge(fine,R,Hnoise)
 K,D,Di,H,Hp0,ZK,Z0,G=stationary_bands_gauge(p,R,Hnoise)
 print('stationary tables',N,time.time()-t0,flush=True)
 Ar,Gt,GA,inv,rr,row,r2,Q=gauge_maps(p,k,Gf[ix]);zero=r2<1e-20
 w,wp,ms,msp=primitive_path(k);Diali=Dif[ix];R0=-2j*GAMMAE if False else -2j*Gmat0
 U0=1j*Garray@Gmat0
 U=np.tile(U0,(n0,1,1,1));Z=np.zeros_like(U)
 # actual grid p0 idx zero, U0 imposed
 def forward(U,Z):
  tu,tz=target_derivs();uf=upsample(U,N,tu)[ix];zf=upsample(Z,N,tz)[ix]
  Rf=Diali[:,:,None]@uf
  R=L**-2*(w[:,:,None,None,None]*Rf+ms[:,:,:,None,None]*R0)
  Rz=L**-3*(w[:,:,None,None,None]*(Diali[:,:,None]@zf)+(wp[:,:,None,None,None]*Rf+msp[:,:,:,None,None]*R0)@Gam)
  un=D[:,None]@np.einsum('plvij,plva->paij',R,Ar,optimize=True)
  zn=D[:,None]@np.einsum('plvij,plva->paij',Rz,Ar,optimize=True)
  un[zero]=U0;zn[zero]=0
  return un,zn
 rho=np.sqrt(r2);wgt=np.where(zero,1,rho)
 for j in range(iters):
  un,zn=forward(U,Z)
  resu=np.max(np.linalg.norm((un-U).reshape(n0,-1),axis=1)/wgt);resz=np.max(np.linalg.norm((zn-Z).reshape(n0,-1),axis=1)/wgt)
  U,Z=un,zn
  print('stationary iterate',N,j,resu,resz,flush=True)
  if max(resu,resz)<1e-10:break
 # true discrete fixed map residual on own grid
 un,zn=forward(U,Z)
 print('stationary own residual',N,np.max(np.linalg.norm((un-U).reshape(n0,-1),axis=1)/wgt),np.max(np.linalg.norm((zn-Z).reshape(n0,-1),axis=1)/wgt),flush=True)
 normD=np.linalg.norm(D[:,None]@Diali,ord=2,axis=(-2,-1));normA=np.linalg.norm(Ar,ord=2,axis=(-2,-1));rhof=np.linalg.norm(np.expm1(1j*k),axis=2)
 fac=np.sum(abs(w)*normD*normA*rhof/wgt[:,None],axis=1)/L**2
 print('stationary sampled tU',N,np.max(fac),'total sec',time.time()-t0,flush=True)
 return (p,k,ix,U,Z,Ar,Gt,GA,inv,rr,row,r2,Q,w,wp,ms,msp,K,D,Di,H,Hp0,ZK,Z0,Diali,fine,Kf,Df,Dif,Hf,Hpf,ZKf,Z0f)
Garray=G.copy();Gmat0=Garray[0]
def fold_end_arrays(p,k,Kfine,Zfine,w,wp):
 X=PM@Kfine@PP
 ss=w/np.sqrt(M);sp=wp/(M*np.sqrt(M));Xc=np.sum(ss[:,:,None,None]**2*X,axis=1)
 XcS=np.sum((2*ss*sp)[:,:,None,None]*X,axis=1);Xct=Xc.conj().transpose(0,2,1)
 Hc=(PP+Xc)@np.linalg.inv(I+Xct@Xc)@(PP+Xct)
 Rin=np.linalg.inv(I+Xc@Xct);B0=Xct@Rin;If=PP+X;Jf=PM-X;Vc=PM-Xct
 Ep=ss[:,:,None,None]*(Vc@Rin)[:,None]@Jf;Eh=ss[:,:,None,None]*If@(PP@Hc)[:,None]
 Rp0=(Vc@Rin)[:,None]@(sp[:,:,None,None]*Jf-ss[:,:,None,None]*(XcS@Xct@Rin)[:,None]@Jf)
 Rh0=If@(sp[:,:,None,None]*(PP@Hc)[:,None]-ss[:,:,None,None]*(B0@XcS@PP@Hc)[:,None])
 SZ=np.sum(ss[:,:,None,None]*(Ep@Zfine@If),axis=1);HZ=np.sum(ss[:,:,None,None]*(Jf@Zfine@Eh),axis=1)
 EpZM=Ep@Zfine@If@PP+ss[:,:,None,None]*(SZ@B0)[:,None]@Jf
 MZEh=If@(PP@Zfine@Eh+ss[:,:,None,None]*(B0@HZ)[:,None])
 return Ep,Eh,Rp0-EpZM/M,Rh0-MZEh/M

p=np.array([[.7,-.9,1.2,.4],[2.1,.2,-1.4,.8]])
u=p[:,None,:]+2*pi*res[None,:,:];s=np.sum(u*u,axis=-1);b=np.sinc(u/(2*pi));w=np.prod(b**4,axis=-1);f0=4*(.5/np.tan(u[:,:,0]/2)-1/u[:,:,0]);wp=w*f0
Xu=PM@(-2j*np.einsum('nlm,mab->nlab',u,Garray)/s[:,:,None,None])@PP
Xc=np.sum(w[:,:,None,None]**2*Xu,axis=1);S=np.sum((2*w*wp)[:,:,None,None]*Xu,axis=1);Xt=Xc.conj().transpose(0,2,1);V=PM-Xt;Ri=np.linalg.inv(I+Xc@Xt);E=V@Ri;B0=Xt@Ri;Hc=(PP+Xc)@np.linalg.inv(I+Xt@Xc)@(PP+Xt);Hplus=PP@Hc
ss=s[:,:,None,None];ue=u[:,:,0,None,None];ww=w[:,:,None,None];wpp=wp[:,:,None,None]
E0=-ww*E[:,None]@Xu;F0=ww*Xu@Hplus[:,None];E1=ww*E[:,None]@PM;F1=ww*PP@Hplus[:,None]
D0=-E[:,None]@(wpp*Xu-ww*(S@B0)[:,None]@Xu);G0=Xu@(wpp*Hplus[:,None]-ww*(B0@S@Hplus)[:,None]);D1=E[:,None]@(wpp*PM-ww*(S@B0)[:,None]@PM);G1=PP@(wpp*Hplus[:,None]-ww*(B0@S@Hplus)[:,None])
D2=-ss*D0/6+(ue/3)*ww*E[:,None]@Xu;G2=-ss*G0/6-(ue/3)*ww*Xu@Hplus[:,None]
for M in [9,27,81]:
 k=u/M;v=np.prod((np.sinc(u/(2*pi))/np.sinc(k/(2*pi)))**4,axis=-1);vf=4*(.5/np.tan(u[:,:,0]/2)-.5/M/np.tan(k[:,:,0]/2));vprime=v*vf
 Kf,Df,Di,Hf,Hp,ZKf,Z0f,Gf=stationary_bands_gauge(k.reshape(-1,4),2,0);Kf=Kf.reshape(2,n,4,4);Z0f=Z0f.reshape(2,n,4,4)
 Ep,Eh,Rp,Rh=fold_end_arrays(p,k,Kf,Z0f,v,vprime*M)
 DD=Rp/np.sqrt(M);GG=Rh/np.sqrt(M)
 errd=np.linalg.norm(M*M*(DD-D0-D1/M)-D2);errg=np.linalg.norm(M*M*(GG-G0-G1/M)-G2)
 print('exact finite native D2 test',M,errd,errg,'D2norm',np.linalg.norm(D2),'F2norm',np.linalg.norm(G2),flush=True)

```
