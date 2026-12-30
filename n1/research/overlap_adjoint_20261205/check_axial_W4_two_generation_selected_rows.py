import numpy as np,itertools as it,runpy,math,sys
from pathlib import Path
from math import pi
m=runpy.run_path(str(Path(__file__).with_name('check_overlap_q_hessian.py')))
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
 Atr=W@np.linalg.solve(Hess,kap*Qres[:,active].conj().T)
 Kc=kap*I-kap**2*Qres[:,active]@np.linalg.solve(Hess,Qres[:,active].conj().T)
 assert np.linalg.norm(Kc@qp)<3e-9
 return C,ev[0],e,Atr,Kc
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
 out=np.zeros((len(elllist),4,4,4),complex);dk=out.copy()
 for l,ell in enumerate(elllist):
  ko=k+ell;Ko,Doi,Pout,oo,Eout=freek(ko);wo=weights(ko);den=(om+oo)[:,None,None]
  for nu in range(4):
   theta=k[:,nu]+ell[nu]/2
   v=Gam@(np.cos(theta)[:,None,None]*G[nu]-1j*np.sin(theta)[:,None,None]*I)*np.exp(-1j*ell[nu]/2)
   dp=(Eout[0]@v@Ein[1]+Eout[1]@v@Ein[0])/den
   dK=-Doi@(Gam@dp)@Di
   ml=pathmom(k,ell,nu);mr=-pathmom(ko,-ell,nu).conj()
   delta=np.sum((wo*wi)[:,None,None]*dK+(ml*wi)[:,None,None]*K+(wo*mr)[:,None,None]*Ko,axis=0)/L**3
   dk[l,nu]=delta
   out[l,nu]=(I-Pco)@Gam@(-Dco@delta@Dci)@Pci
 # check linear fine gauge gradient projects to root only: output C_q δg at each ell same after q(p) contraction
 dg=np.expm1(1j*elllist)
 Ward=np.einsum('ln,lnij->lij',dg,out)
 err=np.max(abs(Ward-Ward[0]))
 assert err<2e-8,err
 return out.reshape(-1,4,4),dk.reshape(-1,4,4),err

def coarse2(q):
 k=alias(q);K=np.array([coarse(kk)[0] for kk in k]);Kc=np.sum(weights(k)[:,None,None]**2*K,axis=0)/L
 Dc=np.linalg.inv(I+Kc);Pc=Gam@(Dc-PM)
 assert np.max(abs(Pc@Pc-Pc))<2e-9
 # direct total smooth width L² comparison h_M^8
 M=L*L;rr=np.array(list(it.product(range(-(M-1)//2,(M+1)//2),repeat=4)));kk=(q+2*pi*rr)/M
 Sdir=np.prod(B(kk,M)**4,axis=1);Kdir=np.sum(Sdir[:,None,None]**2*freek(kk)[0],axis=0)/M
 assert np.max(abs(Kdir-Kc))<2e-9,np.max(abs(Kdir-Kc))
 return Kc,Dc,Pc

def statDK(q,p,Atr):
 ell=alias(p)
 C,dk,e=Crows(q,ell)
 # color generator stripped, Atr maps unit coarse gauge amplitude to normalized fine aliases
 return np.einsum('aij,av->vij',dk,Atr),e
def Kcoarse2rows(q,ell):
 _,gap,errg,Atr,K1g=gaugecov(ell)
 k=alias(q);ko=k+ell
 K=np.array([coarse(kk)[0] for kk in k]);Ko=np.array([coarse(kk)[0] for kk in ko])
 wi=weights(k);wo=weights(ko)
 dk=np.array([statDK(kk,ell,Atr)[0] for kk in k]).transpose(1,0,2,3)
 _,D2i,H2i=coarse2(q);qo=(q+L*ell+pi)%(2*pi)-pi;_,D2o,H2o=coarse2(qo)
 out=np.zeros((4,4,4),complex);gen=out.copy()
 for nu in range(4):
  ml=pathmom(k,ell,nu);mr=-pathmom(ko,-ell,nu).conj()
  delta=np.sum((wi*wo)[:,None,None]*dk[nu]+(ml*wi)[:,None,None]*K+(wo*mr)[:,None,None]*Ko,axis=0)/L**3
  out[nu]=(I-H2o)@Gam@(-D2o@delta@D2i)@H2i
  gen[nu]=(I-H2o)@PM@delta@PP@H2i
 err=np.max(abs(out-gen));assert err<2e-8
 root=np.einsum('v,vij->ij',np.expm1(1j*ell),out)
 print('q',q,'ell',ell,'second stationary graph norm',np.linalg.norm(out),'root gauge read',np.linalg.norm(root),'direct-general',err,'first Hess gap',gap,flush=True)
 # only chosen p2=0 nonzero fine alias -> root gauge variation zero
 assert np.linalg.norm(root)<2e-8
 return out
q=np.full(4,.1)
for ell in [np.array([2*pi/L,0,0,0]),np.array([2*pi/L,-2*pi/L,0,0])]:
 Kcoarse2rows(q,ell)

