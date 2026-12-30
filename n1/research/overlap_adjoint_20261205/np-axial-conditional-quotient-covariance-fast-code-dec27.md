# Efficient exact Gaussian gauge quotient for rooted ideal alias graphs (small-period diagnostic)

No repository/score writes. Related np-axial-W4-ideal-one-generation-conditional-dec27.md and np-axial-W4-ideal-two-generation-rows-dec27.md. Let d_l be fine link gradient alias, normalized covariance coordinate α_l in orthogonal cell DFT. Fine tree gauge removes root-zero gradients. For nonzero coarse p, root gradient d′(p), set r vector only principal alias r_l0=L² d_l0. Then Q r=d′ for Q=concat rooted Q_r/L², using exact root gradient Ward. Any fine gauge configuration modulo root-zero gradients represented by transverse a_T plus r u_c. In this representative unmasked quadratic action is ½ a_T† K a_T+κ/2|Q a_T+d′u_c|². Complete square in u_c: mean −d′†Q a_T/|d′|², independent covariance 1/(κ|d′|²), residual penalty κ|P′_T Q a_T|²/2. With G_T=diag[(I−d_l d_l†/Δ_l)/Δ_l], A=P′_T Q, normalized transverse covariance

 G*=G_T−G_T A†(κ^-1 I+A G_T A†)^-1 A G_T,
 T=I−r d′†Q/|d′|²,
 C_alt=T G* T†+rr†/(κ|d′|²).

All inversions only 4×4. At p=0 principal harmonic covariance L²/κ I, nonprincipal transverse bare K inverse, root constant gauge irrelevant. Exact alternative linear gauge quotient normalized Gaussian, equivalent for observables vanishing on root-zero gradients. Independent numerical contraction against full tree-slice inverse differs only 6.1155e−15 at p0, 6.6639e−15 at generic p=(.2,−.4,.7,1.3), and 2.88e−18 at p=(0,π,0,−π), despite raw covariance matrix differences 19.89,24.93,7.74. This is a gauge-invariant observable check, not identity of matrices.

Below optimized code vectorizes actual ideal first-generation centered source graph alias Crows. Its vectorized matrix entries independently agree exactly with original row code at p0 and generic chosen p. Also uses signed spatial orbit counts at external q=(.001,0,0,0), checking explicit symmetry partners every50th orbit. Compute same first-generation W4 Ward contraction on periodic coarse sizes with off-grid analytic spin q. Small L=3,J=6,κ1 only, not full admitted physical periods. For other marked ν Hessian use gaugecov_alt and original root/path helpers; no requirement to use W4 observable code. Same donor source helper as prior note, check_overlap_q_hessian.py.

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
 out=np.zeros((n1,4,4,4),complex)
 for nu in range(4):
  theta=k[None,:,nu]+ell[:,None,nu]/2
  v=Gam@(np.cos(theta)[:,:,None,None]*G[nu]-1j*np.sin(theta)[:,:,None,None]*I)*np.exp(-1j*ell[:,None,nu,None,None]/2)
  dp=(Eo[0]@v@Ei[1][None]+Eo[1]@v@Ei[0][None])/den
  dK=-D@(Gam@dp)@Di[None]
  ml=pathmom_all(k,ell,nu);mr=-pathmom_var(ko,-ell,nu).conj()
  delta=np.sum((wi[None,:]*wo)[:,:,None,None]*dK+(ml*wi[None,:])[:,:,None,None]*Ki[None]+(mr*wo)[:,:,None,None]*K,axis=1)/L**3
  out[:,nu]=(I-Pco)@Gam@(-Dco@delta@Dci)@Pci
 Ward=np.einsum('ln,lnij->lij',np.expm1(1j*ell),out)
 err=np.max(abs(Ward-Ward[0]));assert err<2e-8,err
 return out.reshape(-1,4,4),err
q=np.array([.001,0,0,0])
for p in [np.array([0.,0.,0.,0.]),np.array([.3,-.2,.56,.9])]:
 f,e=Crows(q,alias(p));ff,ee=Crows_fast(q,alias(p));print('Crows matrix equivalence',p,np.max(abs(f-ff)),flush=True);assert np.max(abs(f-ff))<1e-11
def run(Nc):
 q=np.array([1e-3,0.,0.,0.]);B0=Bminus(q).conj().T
 counts={}
 for j in it.product(range(Nc),repeat=4):
  js=[min(a,Nc-a) for a in j[1:]];key=(j[0],*sorted(js));counts[key]=counts.get(key,0)+1
 total=0j;pzero=0j;maxerr=0.
 def term(key):
  p=2*pi*np.array(key)/Nc;p=(p+pi)%(2*pi)-pi;ell=alias(p);cov=gaugecov_alt(p)
  fwd,ef=Crows_fast(q,ell);back,eb=Crows_fast((q+p+pi)%(2*pi)-pi,-ell)
  Bq=Bminus((q+p+pi)%(2*pi)-pi)
  R=2*np.einsum('ji,iab,bc,jcd->ad',cov,back,Bq,fwd,optimize=True)
  return np.vdot(B0,R)/np.vdot(B0,B0),max(ef,eb)
 for i,(key,n) in enumerate(counts.items()):
  z,e=term(key);total+=n*z/Nc**4;maxerr=max(maxerr,e)
  if key==(0,0,0,0):pzero=z/Nc**4
  if i%50==0:
   key2=(key[0],(-key[3])%Nc,key[2],key[1]);z2,_=term(key2)
   assert abs(z-z2)<2e-8
   print('fast progress',Nc,i,len(counts),flush=True)
 print('FAST ORBIT',Nc,'total',total,'pzero',pzero,'nonzero',total-pzero,'reps',len(counts),'ward',maxerr,flush=True)
for Nc in map(int,sys.argv[1:]):run(Nc)

```

## Periodic orbit-grid extension (01:24 UTC)
At q=(0.001,0,0,0), the same ideal first conditional with Nc=4,6,8,10 gives total respectively −0.00548753006158484, −0.005283490163563195, −0.004974678828546006, −0.003460702530826586. The nonzero-mode contributions are −0.00158128179769843, −0.00451188556822761, −0.00473053831205311, −0.003360702575271094. Last Nc=10 run has 560 orbit representatives, gauge-root Ward residual 1.4813150874695243e−13, imaginary total 7.985133631342297e−15 and p=0 contribution −9.999995555549213e−5. These are floating diagnostics for finite complete ideal rows; the nonzero-mode sequence has not converged and is not a rigorous sign for a BZ or stationary coefficient.
