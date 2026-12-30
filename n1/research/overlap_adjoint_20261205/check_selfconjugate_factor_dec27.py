"""Independent self-conjugate p factor check using actual two physical fibers and real field finite differences."""
import numpy as np,itertools as it,runpy,sys,time,os
from scipy.linalg import block_diag
from pathlib import Path
from math import pi
here=Path(__file__).parent;helper=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('check_overlap_q_hessian.py')
mod=runpy.run_path(str(helper));Ga=mod['Gamma'];gam=mod['G'];I=mod['I'];spec=mod['spec'];vert=mod['vert']
dat=np.load(here/'q_profile_fine6_analytic_dec27.npz');L=int(dat['L']);Nc=int(dat['Nc']);J=int(dat['J']);m=J-1;Nf=L*Nc
bits=np.array([int(x)for x in os.environ.get('PKEY','0,0,0,0').split(',')]);assert len(bits)==4 and np.all((bits==0)|(bits==1))
p=pi*bits;al=np.array(list(it.product(range(-L//2+1,L//2+1),repeat=4)));k=(p+2*pi*al)/L
mom=dat['mom'];lookup={tuple(z):i for i,z in enumerate(mom)};inds=(bits+2*al+Nf//2)%Nf-Nf//2
Qalias=np.array([dat['Q'][lookup[tuple(n)]]for n in inds])
Rn=len(al);F=4*Rn;Gd=4*Rn;E=2*Rn+2;res=al.copy();Vf=Nf**4
idx={tuple(z):i for i,z in enumerate(al)};l0=idx[(0,0,0,0)];perms=list(it.permutations(range(4)));kappa=1.;patch=(2*J+6)*L+1
def wrap(a):return (a+L//2)%L-L//2
def W(z,n=L,pow=m):
 z=np.asarray(z);return (np.mean(np.exp(1j*np.arange(-(n//2),n//2+1)[:,None]*z.reshape(1,-1)),axis=0)**pow).reshape(z.shape)
def to_mat(B):return B.transpose(0,2,1,3).reshape(F,F)
def to_blocks(B):return B.reshape(Rn,4,Rn,4).transpose(0,2,1,3)
def trace_vec(X):return -np.trace(gam[1,:2,2:].conj().T@X[:2,2:])/6 # two charged adjoint channels; raw/h²
# Actual root-invariant Gaussian quotient covariance.
g=np.expm1(1j*k);gp=np.expm1(1j*p);Dlt=np.sum(abs(g)**2,axis=1)
uw=W(k,patch,1);ww=W(k,L,J);psi=np.zeros((Rn,4),complex)
for perm in perms:
 for t,i in enumerate(perm):
  before=perm[:t];after=perm[t+1:]
  bef=np.prod(uw[:,before],axis=1)if before else np.ones(Rn);aft=np.prod(ww[:,after],axis=1)if after else np.ones(Rn)
  a=np.divide(uw[:,i]-1,g[:,i],out=np.zeros(Rn,complex),where=abs(g[:,i])>1e-12)
  b=np.divide(uw[:,i]-ww[:,i],g[:,i],out=np.zeros(Rn,complex),where=abs(g[:,i])>1e-12)
  psi[:,i]+=bef*(b*aft-a)/24
e=np.exp(1j*np.arange(L)[:,None,None]*k[None]).sum(axis=0)
Qr=np.concatenate([L**-2*(np.diag(np.prod(ww[a])*e[a])+np.outer(gp,psi[a]))for a in range(Rn)],axis=1)
Gt=block_diag(*[((I-np.outer(x,x.conj())/d)/d if d>1e-14 else (L**2/kappa)*I)for x,d in zip(g,Dlt)])
dp=np.vdot(gp,gp).real
if dp<1e-14:Cov=Gt
else:
 Pr=I-np.outer(gp,gp.conj())/dp;A=Pr@Qr
 Gc=Gt-Gt@A.conj().T@np.linalg.solve(I/kappa+A@Gt@A.conj().T,A@Gt)
 rr=np.zeros(Gd,complex);rr[4*l0:4*l0+4]=L**2*g[l0]
 T=np.eye(Gd)-rr[:,None]@(gp.conj()[None]@Qr)/dp
 Cov=T@Gc@T.conj().T+np.outer(rr,rr.conj())/(kappa*dp)
print('C principal transverse',Cov[4*l0+2:4*l0+4,4*l0+2:4*l0+4],flush=True)
Q=block_diag(*Qalias)
# Independent full tree slice covariance congruence from root-fixed gradient.
Ucell=np.kron(np.exp(1j*res@k.T)/L**2,I);phi=np.zeros((Rn,Gd),complex);bad=set()
for z0 in sorted(res.tolist(),key=lambda z:sum(abs(a)for a in z)):
 z=np.array(z0)
 if not np.any(z):continue
 i=np.where(z!=0)[0][-1];par=z.copy();par[i]-=np.sign(z[i]);base=par if z[i]>0 else z
 edge=4*idx[tuple(base)]+i;bad.add(edge)
 phi[idx[tuple(z)]]=phi[idx[tuple(par)]];phi[idx[tuple(z)],edge]-=np.sign(z[i])
Dr=np.zeros((Gd,Rn),complex)
for n,r0 in enumerate(res):
 for i in range(4):
  u=r0.copy();u[i]+=1;ur=wrap(u);cell=(u-ur)//L
  Dr[4*n+i,idx[tuple(ur)]]+=np.exp(1j*p@cell);Dr[4*n+i,n]-=1
Gtree=Ucell.conj().T@(np.eye(Gd)+Dr@phi)@Ucell
active=[i for i in range(Gd)if i not in bad];Bt=Ucell.conj().T[:,active]
Kbare=block_diag(*[(np.vdot(x,x)).real*I-np.outer(x,x.conj())for x in g])
Ct=Bt@np.linalg.solve(Bt.conj().T@(Kbare+kappa*Qr.conj().T@Qr)@Bt,Bt.conj().T)
covcheck=np.linalg.norm(Gtree@Cov@Gtree.conj().T-Ct);qcheck=np.linalg.norm(Gtree.T@Q@Gtree.conj()-Q)
print('independent tree/quotient covariance congruence',covcheck,'q root-gradient invariance',qcheck,flush=True)
assert max(covcheck,qcheck)<1e-10
Mq=Cov@Q.T@Cov;Mt=Ct@Q.T@Ct
mcheck=np.linalg.norm(Gtree@Mq@Gtree.conj().T-Mt)
print('M tree/quotient congruence',mcheck,flush=True);assert mcheck<1e-9
merr=np.linalg.norm(Mq-Mq.conj().T);Mv=(Mq+Mq.conj().T)/2;evals,evec=np.linalg.eigh(Mv)
# Reflection in e3 preserves p and profile e2, flips pseudoscalar/axial orientation.
refaxis=next((i for i in [2,3,0] if bits[i]==0),2);rfl=np.eye(4);rfl[refaxis,refaxis]=-1;Rmat=np.zeros((Gd,Gd),complex)
for l,z in enumerate(al):
 target=rfl@k[l];a=np.argmin(np.max(abs(np.exp(1j*(k-target))-1),axis=1));assert np.max(abs(np.exp(1j*(k[a]-target))-1))<1e-12;phs=np.ones(4,complex);phs[refaxis]=-np.exp(-1j*k[l,refaxis])
 Rmat[4*a:4*a+4,4*l:4*l+4]=np.diag(phs)
symerr=np.linalg.norm(Rmat@Mv@Rmat.conj().T+Mv)/np.linalg.norm(Mv)
print('M Hermiticity',merr,'reflection relative',symerr,'trace',np.trace(Mv),'eigen range',evals[0],evals[-1],flush=True)
assert merr<1e-10
symok=symerr<1e-7
print("reflection axis",refaxis,"raw pairing used",symok,flush=True)
th=1e-10*max(abs(evals));ip=np.where(evals>th)[0];im=np.where(evals< -th)[0]
print('M ranks +,-',len(ip),len(im),'discarded eigenvalue abs sum',np.sum(abs(evals[abs(evals)<=th])),'pair residual',np.max(abs(evals[ip]+evals[im][::-1])) if len(ip)==len(im) and len(ip) else None,flush=True)
# Spin external formal p_ext=0 local short-lift reader; three coarse momentum fibers b=0,+1,-1.
ps={0:np.zeros(4),1:p,-1:-p};qs={b:(x+2*pi*al)/L for b,x in ps.items()}
Us={};es={};Ps={};Hs={};S0={};F1={}
for b,x in ps.items():
 q=qs[b];w=3-np.cos(q).sum(1);H=Ga@(w[:,None,None]*I+1j*np.einsum('ni,ijk->njk',np.sin(q),gam))
 ev,V=np.linalg.eigh(H);Us[b]=V;es[b]=ev.reshape(-1);Ps[b]=block_diag(*[v[:,2:]@v[:,2:].conj().T for v in V])
 f=L**-.5*np.prod(W(q),axis=1);S0[b]=np.concatenate([a*I for a in f],axis=1)
 if np.linalg.norm(x)<1e-12:Hs[b]=(I-Ga)/2
 else:
  om=np.sqrt(w*w+np.sum(np.sin(q)**2,axis=1));v=np.sum(abs(f[:,None])**2*np.sin(q)/(om+w)[:,None],axis=0)
  Hs[b]=(I+Ga@((1-v@v)*I+2j*np.einsum('i,ijk->jk',v,gam))/(1+v@v))/2
for a,b in [(0,0),(1,0),(-1,0)]:
 d=es[a][:,None]-es[b][None];u=(es[a]>0).astype(float)[:,None]-(es[b]>0).astype(float)[None]
 F1[a,b]=np.divide(u,d,out=np.zeros_like(d),where=abs(d)>1e-12)
def back(B,a,b):
 x=to_blocks(B);return to_mat(np.einsum('aij,arjk,rlk->aril',Us[a],x,Us[b].conj(),optimize=True))
# Precompute all H1 vertex matrices in flat eigensystem. Alias mapping from central input to +/- output.
HVs={};maps={}
for sign in [1,-1]:
 mp=np.empty((Rn,Rn),int)
 for a in range(Rn):
  for r in range(Rn):mp[a,r]=idx[tuple(wrap(sign*(al[a]-al[r])))]
 wave=sign*k[mp];q0=qs[0][None,:,:]
 theta=q0+wave/2
 A0=Ga@(np.cos(theta)[:,:,:,None,None]*gam[None,None]-1j*np.sin(theta)[:,:,:,None,None]*I)
 A0*=1j*np.exp(-.5j*wave)[:,:,:,None,None]
 HVs[sign]=np.einsum('aji,armjk,rkl->armil',Us[sign].conj(),A0,Us[0],optimize=True);maps[sign]=mp
# Precompute same-link H2 vertices in flat eigensystem, total coarse momentum zero.
mp0=np.empty((Rn,Rn),int)
for a in range(Rn):
 for r in range(Rn):mp0[a,r]=idx[tuple(wrap(al[a]-al[r]))]
wave0=2*pi*al[mp0]/L;theta=qs[0][None]+wave0/2
H20=Ga@(1j*np.sin(theta)[:,:,:,None,None]*gam[None,None]-np.cos(theta)[:,:,:,None,None]*I)
H20*=-np.exp(-.5j*wave0)[:,:,:,None,None]
HV2=np.einsum('aji,armjk,rkl->armil',Us[0].conj(),H20,Us[0],optimize=True)
pos={b:np.where(es[b]>0)[0]for b in ps};neg={b:np.where(es[b]<0)[0]for b in ps}
def second_proj_term(h,sign):
 # h maps central eigenbasis -> sign intermediate eigenbasis.
 hs=h;hh=h.conj().T;T=np.zeros((F,F),complex)
 for A0,B0,As,Bs,sgn in [(pos[0],neg[0],pos[sign],neg[sign],1),(neg[0],pos[0],neg[sign],pos[sign],-1)]:
  den=es[sign][As][None,:]-es[0][B0][:,None]
  x=hh[np.ix_(B0,As)]/den
  T[np.ix_(B0,B0)]+=sgn*x@x.conj().T
  d1=es[0][A0][:,None]-es[sign][Bs][None,:];d2=es[0][A0][:,None]-es[0][B0][None,:]
  x=sgn*((hh[np.ix_(A0,Bs)]/d1)@hs[np.ix_(Bs,B0)])/d2
  T[np.ix_(A0,B0)]+=x;T[np.ix_(B0,A0)]+=x.conj().T
 return T
# Precompute path support and exactly the same path-order shared signed line indicators.
weights=np.ones(1)
for _ in range(m):weights=np.convolve(weights,np.ones(L)/L)
offs=np.arange(-(len(weights)//2),len(weights)//2+1);rp=np.array(list(it.product(offs,repeat=4)));wp=np.prod(weights[rp-offs[0]],axis=1)
rpres=wrap(rp); cells=(rp-rpres)//L
rid=np.ravel_multi_index((rpres+L//2).T,(L,)*4)
ph={b:L**-.5*wp*np.exp(1j*cells@x)for b,x in ps.items()}
ar={b:np.exp(1j*qs[b]@res.T)for b in ps}
PP=[]
for order in perms:
 ops=[]
 for ti,i in enumerate(order):
  for nn in range(max(abs(offs))):
   mask=np.where(np.abs(rp[:,i])>nn)[0]
   base=np.zeros((len(mask),4),int)
   for j in order[:ti]:base[:,j]=rp[mask,j]
   sg=np.sign(rp[mask,i]);base[:,i]=np.where(sg>0,nn,-nn-1)
   re=wrap(base);cell=(base-re)//L
   rd=np.ravel_multi_index((re+L//2).T,(L,)*4)
   ops.append((mask,rd,i,sg*np.exp(1j*cell@p)))
 PP.append(ops)
Uphase=np.exp(1j*res@k.T);Uzero=np.exp(1j*res@(2*pi*al/L).T)
def path_jets(v):
 # v already complex unit Fourier-coordinate amplitudes; field +wave + conjugate.
 zeta=Uphase@v.reshape(Rn,4)
 coeff=np.zeros(len(rp),complex);coef2=np.zeros(len(rp),complex)
 for ops in PP:
  ell=np.zeros(len(rp),complex)
  for mask,rd,i,a in ops:ell[mask]+=a*zeta[rd,i]
  coeff+=ell/24;coef2+=2*abs(ell)**2/24
 def col(b,x):
  z=ph[b]*x
  rr=np.bincount(rid,weights=z.real,minlength=Rn)+1j*np.bincount(rid,weights=z.imag,minlength=Rn)
  return np.concatenate([a*I for a in ar[b]@rr],axis=1)
 S1={(1,0):1j*col(0,coeff),(-1,0):1j*col(0,coeff.conj()),(0,1):1j*col(1,coeff.conj()),(0,-1):1j*col(-1,coeff)}
 S2=-col(0,coef2)
 # Fine Wilson same-link a² coefficient at total coarse p=0.
 a2=Uzero.conj().T@(2*abs(zeta)**2)/Rn
 return S1,S2,a2
Fp=np.array([4*i+j for i in range(Rn)for j in [0,1]]);Gm=[2,3];IdF=np.eye(F)
def mkR(S,rev,order):
 af=np.vstack([IdF[Fp]if order==0 else np.zeros((len(Fp),F)),S[Gm]])
 ag=np.vstack([rev.conj().T[Fp],I[Gm]if order==0 else np.zeros((2,4))])
 return np.concatenate([af,ag],axis=1),ag
R0={};ag0={};G0={};Q0={};M0={};N0={}
for b in ps:
 R0[b],ag0[b]=mkR(S0[b],S0[b],0);Q0[b]=block_diag(Ps[b],I-Hs[b])
 Z=R0[b]@Q0[b]@R0[b].conj().T;G0[b]=np.linalg.inv(Z)
 M0[b]=(I-Hs[b])@ag0[b].conj().T;N0[b]=ag0[b]@Hs[b]
 assert np.linalg.norm(M0[b]@G0[b]@N0[b])<1e-9
 print('flat Z gap',b,np.linalg.eigvalsh(Z)[0],flush=True)
def response(v,details=False):
 S1,S2,a2=path_jets(v)
 P1={};P2eig=F1[0,0]*to_mat(np.einsum('aruij,aru->arij',HV2,a2[mp0],optimize=True))
 for sign in [1,-1]:
  amp=v.reshape(Rn,4);amp=amp if sign==1 else amp.conj()
  h=to_mat(np.einsum('aruij,aru->arij',HVs[sign],amp[maps[sign]],optimize=True))
  p1=back(F1[sign,0]*h,sign,0);P1[sign,0]=p1;P1[0,sign]=p1.conj().T
  P2eig+=2*second_proj_term(h,sign)
 P2=back(P2eig,0,0)
 R1={};AG1={};M1={};N1={};Q1={}
 for a,b in [(1,0),(0,1),(-1,0),(0,-1)]:
  R1[a,b],AG1[a,b]=mkR(S1[a,b],S1[b,a],1)
  Q1[a,b]=block_diag(P1[a,b],np.zeros((4,4)))
 for a,b in R1:
  M1[a,b]=(I-Hs[a])@AG1[b,a].conj().T;N1[a,b]=AG1[a,b]@Hs[b]
 R2,AG2=mkR(S2,S2,1);Q2=block_diag(P2,np.zeros((4,4)))
 M2=(I-Hs[0])@AG2.conj().T;N2=AG2@Hs[0]
 Rb=R0[0];Qb=Q0[0];Gb=G0[0]
 Z2=R2@Qb@Rb.conj().T+Rb@Q2@Rb.conj().T+Rb@Qb@R2.conj().T
 G2=0;Y2=0;Z1s={}
 for b in [1,-1]:
  Z1=R1[b,0]@Qb@Rb.conj().T+R0[b]@Q1[b,0]@Rb.conj().T+R0[b]@Q0[b]@R1[0,b].conj().T
  Z1s[b]=Z1
  Z2+=2*(R1[0,b]@Q1[b,0]@Rb.conj().T+R1[0,b]@Q0[b]@R1[0,b].conj().T+Rb@Q1[0,b]@R1[0,b].conj().T)
  G1=-G0[b]@Z1@Gb
  G2+=2*Gb@Z1.conj().T@G0[b]@Z1@Gb
  Y2-=2*(M1[0,b]@G1@N0[0]+M1[0,b]@G0[b]@N1[b,0]+M0[0]@G1.conj().T@N1[b,0])
 G2-=Gb@Z2@Gb
 Y2-=M2@Gb@N0[0]+M0[0]@G2@N0[0]+M0[0]@Gb@N2
 if details:
  err=np.linalg.norm(P2-Ps[0]@P2-P2@Ps[0]-2*sum(P1[0,b]@P1[b,0]for b in [1,-1]))
  return trace_vec(Y2),err,Y2
 return trace_vec(Y2)

from scipy.linalg import eigh
# p=π e1, one real transverse helical field; use actual two physical coarse fibers (not duplicate ±).
assert np.array_equal(bits,[1,0,0,0])
v=np.zeros(Gd,complex);ln=idx[(-1,0,0,0)]
v[4*l0+2]=1;v[4*l0+3]=1j;v[4*ln+2]=1;v[4*ln+3]=-1j
assert np.max(abs((Uphase@v.reshape(Rn,4)).imag))<1e-12
mixed,perr,Ymixed=response(v,True)
S1,S2,a2=path_jets(v)
h=to_mat(np.einsum('aruij,aru->arij',HVs[1],v.reshape(Rn,4)[maps[1]],optimize=True))
h1=back(h,1,0);H2eig=.5*to_mat(np.einsum('aruij,aru->arij',HV2,a2[mp0],optimize=True))
H20=back(H2eig,0,0)
Hfree={b:block_diag(*[u@np.diag(e)@u.conj().T for u,e in zip(Us[b],es[b].reshape(Rn,4))])for b in [0,1]}
H0big=block_diag(Hfree[0],Hfree[1]);zero=np.zeros((F,F),complex)
H1big=np.block([[zero,h1.conj().T],[h1,zero]])
H2big=block_diag(H20,zero)
S0big=block_diag(S0[0],S0[1]);zs=np.zeros_like(S0[0])
S1big=np.block([[zs,S1[0,1]],[S1[1,0],zs]])
S2big=block_diag(.5*S2,zs)
Hc=block_diag(Hs[0],Hs[1]);If=np.eye(2*F);Ig=np.eye(8)
Fpbig=np.array([4*j+i for j in range(2*Rn)for i in [0,1]]);Gmbig=np.array([2,3,6,7])
def actual(eps):
 H=H0big+eps*H1big+.5*eps**2*H2big
 _,U=eigh(H,subset_by_index=[F,2*F-1]);P=U@U.conj().T
 S=S0big+eps*S1big+.5*eps**2*S2big
 AF=np.vstack([If[Fpbig],S[Gmbig]]);AG=np.vstack([S.conj().T[Fpbig],Ig[Gmbig]])
 Z=AF@P@AF.conj().T+AG@(Ig-Hc)@AG.conj().T
 return -(Ig-Hc)@AG.conj().T@np.linalg.solve(Z,AG@Hc)
Y00=actual(0.)[:4,:4];expect=Ymixed/2
print('SELF FACTOR expected norm',np.linalg.norm(expect),'expected axial/h²',trace_vec(expect),'mixed axial/h²',mixed,flush=True)
errs=[]
for ep in [.005,.0025,.00125]:
 fd=(actual(ep)[:4,:4]+actual(-ep)[:4,:4]-2*Y00)/ep**2
 rel=np.linalg.norm(fd-expect)/max(1e-15,np.linalg.norm(expect));errs.append(rel)
 print('SELF FACTOR FD',ep,'relative error',rel,'actual axial',trace_vec(fd),flush=True)
assert errs[-1]<1e-4 and errs[0]/errs[1]>3.8 and errs[1]/errs[2]>3.8
