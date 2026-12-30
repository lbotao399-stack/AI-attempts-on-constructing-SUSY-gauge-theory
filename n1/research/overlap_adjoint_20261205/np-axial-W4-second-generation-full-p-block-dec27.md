# Second-generation complete ideal conditional W4 contribution at one coarse Fourier block

Research only. This is a single momentum block, not a stationary integral or native normalization. The first stationary gauge response and exact centered source spin transfer are described in np-axial-W4-ideal-two-generation-rows-dec27.md. The second gauge Schur Hessian uses the exact first stationary K1. The full p=(π,0,0,0) conditional has all 81 aliases, including their cross-covariances. Proper spatial signed rotations reduce evaluations to twelve representatives and preserve the axis external q=(0.02,0,0,0). A direct transformed row checks the symmetry. No independent numerical certificate is claimed.

The helper for Clifford matrices and overlap spectral formula is check_overlap_q_hessian.py, SHA256 b7cc719ee3565bad4549e8de01c3248a235de88d3f20f63941e1a300b85dec22. Exact runnable Python code in the attached cloud environment:

```python
import numpy as np,itertools as it,runpy,math,sys
from math import pi
m=runpy.run_path('check_overlap_q_hessian.py')
G=m['G'];Gam=m['Gamma'];I=m['I'];spec=m['spec'];PP=(I+Gam)/2;PM=(I-Gam)/2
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
q=np.array([.02,0.,0.,0.]);p=np.array([pi,0.,0.,0.]);qo=(q+p+pi)%(2*pi)-pi
rots=rotations()
ell=alias(p)
# Verify first-generation vector graph symmetry on arbitrary representative before second.
ltest=ell[5];C0,_,_=Crows_fast(q,ltest[None])
for R,U in rots[::4]:
 Cr,_,_=Crows_fast(q,(R@ltest)[None])
 err=np.max(abs(Cr-trans(C0,ltest,R,U)));print('rot test',err,flush=True);assert err<2e-9
fwd=np.zeros((n,4,4,4),complex);back=np.zeros_like(fwd);seen=set();reps=0
for l in range(n):
 if l in seen:continue
 e=ell[l];cf=C2row(q,e);cb=C2row(qo,-e);reps+=1
 for R,U in rots:
  l2=idx[tuple(R@res[l])]
  assert np.max(abs(R@e-ell[l2]))<1e-12
  if l2 not in seen:
   fwd[l2]=trans(cf,e,R,U);back[l2]=trans(cb,-e,R,U);seen.add(l2)
 print('second reps',reps,'filled',len(seen),'graph norm',np.linalg.norm(cf),flush=True)
 if reps==1:
  # direct transformed second row check
  R,U=rots[5];l2=idx[tuple(R@res[l])];direct=C2row(q,ell[l2])
  assert np.max(abs(direct-fwd[l2]))<2e-8
  print('rot second exact agreement',np.max(abs(direct-fwd[l2])),flush=True)
# root gradient of all aliases same
for arr,ls in [(fwd,ell),(back,-ell)]:
 ward=np.einsum('ln,lnij->lij',np.expm1(1j*ls),arr);err=np.max(abs(ward-ward[0]));print('second Ward root residual',err,flush=True);assert err<2e-8
cov=second_cov(p);B0=Bminus2(q).conj().T;Bq=Bminus2(qo)
W=2*np.einsum('ji,iab,bc,jcd->ad',cov,back.reshape(-1,4,4),Bq,fwd.reshape(-1,4,4),optimize=True)
z=np.vdot(B0,W)/np.vdot(B0,B0)
print('SECOND FULL P-BLOCK',p,'q',q,'unscaled projection',z,'res',np.linalg.norm(W-z*B0),'reps',reps,flush=True)

```

## Independent analytic soft projector derivative
The Bminus2 helper used centered finite differences. To check its normalization and phase, the same free two-step projector is the single smooth width M=L² projector with K(q)=M^-1 Σ w_M² K_f((q+2πr)/M). Differentiate weights and K_f by chain rule. Crucially the real-momentum H derivative equals i times the anti-Hermitian gauge vertex at zero gauge momentum. The divided difference for the plus projector is off-diagonal/(2ω), and ∂K_f=−D_f^-1 Γ ∂P_f D_f^-1. Then B=−i P∂P(1−P). The exact analytic formula agrees with original numerical Bminus2 respectively 6.0062e−12 and 1.7421e−11 in Frobenius norm at q=(.02,0,0,0) and q'=(-π+.02,0,0,0). The factors of i in the real-momentum derivative are independently tested by this comparison. Reproducible extension to the code above (before final q loop):
```python

def coarse2_analytic_derivative(q,mu=0):
 M=L*L;k=(q+2*pi*np.array(list(it.product(range(-(M-1)//2,(M+1)//2),repeat=4))))/M
 K,D,_,om,E=freek(k)
 w=np.prod(B(k,M)**4,axis=1)
 wp=4*B(k[:,mu],M)**3*Bprime(k[:,mu],M)*np.prod(B(k[:,[j for j in range(4) if j!=mu]],M)**4,axis=1)
 v=1j*Gam@(np.cos(k[:,mu])[:,None,None]*G[mu]-1j*np.sin(k[:,mu])[:,None,None]*I)
 dp=(E[0]@v@E[1]+E[1]@v@E[0])/(2*om[:,None,None])
 dk=-D@(Gam@dp)@D
 kc=np.sum(w[:,None,None]**2*K,axis=0)/M;dc=np.linalg.inv(I+kc);pc=Gam@(dc-PM)
 dkc=np.sum((2*w*wp)[:,None,None]*K+w[:,None,None]**2*dk,axis=0)/M**2
 dpc=Gam@(-dc@dkc@dc)
 return -1j*pc@dpc@(I-pc)
for q in [np.array([.02,0.,0.,0.]),np.array([-pi+.02,0.,0.,0.])]:
 Ba=coarse2_analytic_derivative(q);Bf=Bminus2(q)
 print('exact analytic derivative difference',np.linalg.norm(Ba-Bf),'max',np.max(abs(Ba-Bf)),flush=True)

```

## Completed finite block result
All 81 aliases filled by 12 proper spatial orbit representatives. The first direct transformed second-row agreement was 1.04e−17. Forward/reverse root Ward residuals 8.582937747229195e−17 and 7.382988208690555e−15. Complete unscaled projection +0.10285235575955581 + 4.582844397471717e−17 i, off-line residual 1.6414226173819374e−17. This is a **single positive p-block** of the ideal second-generation W4 contribution before division by the coarse momentum-grid volume. It establishes nontrivial second-generation stationary input and shows why the sign of a bare full Gaussian integral cannot be assigned to each conditional momentum block. It does not determine the total second-generation contribution, actual stationary axial endpoint or physical q coefficient. 
