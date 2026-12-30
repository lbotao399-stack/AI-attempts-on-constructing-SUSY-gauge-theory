"""Selected principal two-transverse-mode helical Y Hessian, rooted covariance marginal. Small ideal period; no native result."""
import numpy as np,itertools as it,runpy,sys,os,json
from scipy.linalg import block_diag,eigh
from pathlib import Path
from math import pi,factorial
helper=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('check_overlap_q_hessian.py')
mod=runpy.run_path(str(helper))
Ga=mod['Gamma'];gam=mod['G'];I=mod['I'];spec=mod['spec'];vert=mod['vert']
L=3;Nc=4;m=5;formal_zero=True;p0=np.zeros(4);pG=2*pi/Nc*np.array([1,0,0,0]);k=(pG+2*pi*np.array([0,1,0,0]))/L;mu=0
aliases=np.array(list(it.product(range(-1,2),repeat=4))); Rn=len(aliases);fib=[-1,0,1];nF=4*Rn*len(fib);nG=4*len(fib)
ps=[p0+u*pG for u in fib];qs=[(p+2*pi*aliases)/L for p in ps];qall=np.concatenate(qs)
perms=list(it.permutations(range(4)))
def W(z):return np.mean(np.exp(1j*np.arange(-1,2)*z))**m
def dd(z,k):
 assert abs(np.expm1(1j*k))>1e-12
 return (W(z+k)-W(z))/np.expm1(1j*k)
def dd2(z,k,l):return (W(z+k+l)-W(z+k)-W(z+l)+W(z))/(np.expm1(1j*k)*np.expm1(1j*l))
def s0(q):return L**-.5*np.prod([W(x) for x in q])
def s1(q,k):
 return L**-.5*sum(dd(q[mu],k[mu])*np.prod([W(q[j]+k[j]*(p.index(j)<p.index(mu)))for j in range(4)if j!=mu])for p in perms)/24
def s2(q,k,l):
 return L**-.5*sum(dd2(q[mu],k[mu],l[mu])*np.prod([W(q[j]+(k[j]+l[j])*(p.index(j)<p.index(mu)))for j in range(4)if j!=mu])for p in perms)/24
def find(srcq,shift,target):
 err=np.exp(1j*(qs[target]-srcq-shift))-1
 r=np.argmin(np.max(abs(err),axis=1));assert np.max(abs(err[r]))<1e-12
 return target*Rn+r

# Exact rooted gauge conditional covariance, one color, p=pG.
J=6; dpatch=(2*J+6)*L+1; kappa=1.
k_g=(pG+2*pi*aliases)/L
q=np.exp(1j*k_g)-1; qp=np.exp(1j*pG)-1
def box(z,n):return np.mean(np.exp(1j*np.arange(-(n//2),n//2+1)[:,None]*z),axis=0)
wv=box(k_g.reshape(-1),L).reshape(Rn,4)**J
uv=box(k_g.reshape(-1),dpatch).reshape(Rn,4)
bv=np.prod(wv,axis=1); ev=np.exp(1j*np.arange(L)[:,None,None]*k_g[None]).sum(axis=0)
psi=np.zeros((Rn,4),complex)
for perm in perms:
 for t,i in enumerate(perm):
  pred=perm[:t];succ=perm[t+1:]
  bef=np.prod(uv[:,pred],axis=1) if pred else np.ones(Rn)
  aft=np.prod(wv[:,succ],axis=1) if succ else np.ones(Rn)
  rr=np.divide(uv[:,i]-1,q[:,i],out=np.zeros(Rn,complex),where=np.abs(q[:,i])>1e-11)
  tt=np.divide(uv[:,i]-wv[:,i],q[:,i],out=np.zeros(Rn,complex),where=np.abs(q[:,i])>1e-11)
  psi[:,i]+=bef*(tt*aft-rr)/24
Qr=np.concatenate([L**-2*(np.diag(bv[a]*ev[a])+np.outer(qp,psi[a]))for a in range(Rn)],axis=1)
assert max(np.linalg.norm(Qr[:,4*a:4*a+4]@q[a]-L**-2*qp)for a in range(Rn))<1e-12
K=block_diag(*[(np.vdot(x,x)).real*np.eye(4)-np.outer(x,x.conj()) for x in q])
res=aliases.copy();coord={tuple(z):i for i,z in enumerate(res)}
def Ualias(shift):return L**-2*np.exp(1j*res@((shift+2*pi*aliases)/L).T)
Ug=np.kron(Ualias(pG),np.eye(4));bad=set()
for z in res:
 if not np.any(z):continue
 i=np.where(z!=0)[0][-1];parent=z.copy();parent[i]-=np.sign(z[i]);base=parent if z[i]>0 else z
 bad.add(4*coord[tuple(base)]+i)
live=[i for i in range(4*Rn)if i not in bad];B=Ug.conj().T[:,live]
Hslice=B.conj().T@(K+kappa*Qr.conj().T@Qr)@B
Cv=B@np.linalg.solve(Hslice,B.conj().T)
ce,cv=np.linalg.eigh(Cv)
l0=np.where(np.all(aliases==0,axis=1))[0][0];sel=[4*l0+2,4*l0+3]
C2=Cv[np.ix_(sel,sel)]
print('selected C2 marginal',repr(C2),'slice gap',np.linalg.eigvalsh(Hslice)[0])
assert abs(C2[0,1])<1e-11 and abs(C2[0,0]-C2[1,1])<1e-11
# Unit physical Fourier-coordinate helical amplitudes before division by sqrt(Vf).
sgn=int(os.environ.get('HEL_SIGN','1')); assert sgn in [-1,1]
v=np.array([0,0,1,1j*sgn],complex)
zeta=np.exp(1j*res@(pG/L))[:,None]*v[None,:]
# Root-fixed gradient makes this projected two-mode field obey the selected tree slice.
phi=np.zeros(Rn,complex)
for zz in sorted(res.tolist(),key=lambda z:sum(abs(x)for x in z)):
 z=np.array(zz)
 if not np.any(z):continue
 i=np.where(z!=0)[0][-1]; par=z.copy();par[i]-=np.sign(z[i])
 phi[coord[tuple(z)]]=phi[coord[tuple(par)]]-zeta[coord[tuple(par)],i] if z[i]>0 else phi[coord[tuple(par)]]+zeta[coord[tuple(z)],i]
for idr,r0 in enumerate(res):
 for i in range(4):
  u=r0.copy();u[i]+=1
  ur=(u+L//2)%L-L//2;cell=(u-ur)//L
  zeta[idr,i]+=np.exp(1j*pG@cell)*phi[coord[tuple(ur)]]-phi[idr]
print('helicity',sgn,'tree residual',np.max(np.abs(zeta.reshape(-1)[list(bad)])),flush=True)
assert np.max(np.abs(zeta.reshape(-1)[list(bad)]))<1e-11
helical=True
# Real field a(x)=zeta exp(ipG cell)+conj; amplitudes unit Fourier-coordinate (volume factor applied later).
# Fiber amplitude is deliberately unit-cell scaled; a normalized global Fourier realization adds 1/sqrt(Vc).
Ares={1:zeta,-1:zeta.conj()}
A2res={2:Ares[1]**2,-2:Ares[-1]**2,0:2*Ares[1]*Ares[-1]}
A={s:L**-2*Ualias(s*pG).conj().T@v for s,v in Ares.items()}
A2={s:L**-2*Ualias(s*pG).conj().T@v for s,v in A2res.items()}
# Evaluate all same-order path integrals for the covariance direction, then Fourier transform.
weights=np.ones(1)
for _ in range(m):weights=np.convolve(weights,np.ones(L)/L)
offs=np.arange(-len(weights)//2+1,len(weights)//2+1)
rp=np.array(list(it.product(offs,repeat=4))); wp=np.prod(weights[rp-offs[0]],axis=1)
lp1=np.zeros(len(rp),complex);lp20=np.zeros(len(rp),complex);lp22=np.zeros(len(rp),complex)
for order in perms:
 lp=np.zeros(len(rp),complex)
 for ti,i in enumerate(order):
  for nn in range(max(abs(offs))):
   mask=np.abs(rp[:,i])>nn
   base=np.zeros((mask.sum(),4),int)
   for j in order[:ti]:base[:,j]=rp[mask,j]
   sg=np.sign(rp[mask,i]);base[:,i]=np.where(sg>0,nn,-nn-1)
   re=(base+L//2)%L-L//2;y=(base-re)//L
   rid=np.ravel_multi_index((re+L//2).T,(L,)*4)
   lp[mask]+=sg*Ares[1][rid,i]*np.exp(1j*y@pG)
 lp1+=lp/24;lp20+=2*abs(lp)**2/24;lp22+=lp**2/24
ph=np.exp(1j*qall@rp.T)*(L**-.5)*wp[None,:]
S1coef={1:1j*ph@lp1,-1:1j*ph@lp1.conj()}
S2coef={0:-ph@lp20,2:-ph@lp22,-2:-ph@lp22.conj()}
Hblocks=[]
for q in qall:
 w=3-np.cos(q).sum();Hblocks.append(Ga@(w*I+1j*np.einsum('i,ijk->jk',np.sin(q),gam)))
H0=block_diag(*Hblocks);H1=np.zeros_like(H0);H2=np.zeros_like(H0)
S0=np.zeros((nG,nF),complex);S1=np.zeros_like(S0);S2=np.zeros_like(S0);Hc=[]
for b,p in enumerate(ps):
 q=qs[b];ee,pp=spec(q);f=np.array([s0(x)for x in q])
 if np.linalg.norm(p)<1e-12:Hc.append((I-Ga)/2)
 else:
  v=np.sum(abs(f[:,None])**2*np.sin(q)/(ee+(3-np.cos(q).sum(1)))[:,None],axis=0)
  Hc.append((I+Ga@((1-v@v)*I+2j*np.einsum('i,ijk->jk',v,gam))/(1+v@v))/2)
 for l,q0 in enumerate(q):
  source=b*Rn+l;sl=slice(4*source,4*source+4)
  S0[4*b:4*b+4,sl]=s0(q0)*I
  for sig in [-1,1]:
   t=b+sig
   if not 0<=t<3:continue
   S1[4*t:4*t+4,sl]+=S1coef[sig][source]*I
   for g,al in enumerate(aliases):
    ka=(sig*pG+2*pi*al)/L;j=find(q0,ka,t);dst=slice(4*j,4*j+4)
    amp=A[sig][g];Hv=sum(vert(q0[None],ka,i)[0]*np.exp(-.5j*ka[i])*(1j*amp[i])for i in range(4))
    H1[dst,sl]+=Hv
  for sig in [-2,0,2]:
   t=b+sig
   if not 0<=t<3:continue
   S2[4*t:4*t+4,sl]+=S2coef[sig][source]*I
   for g,al in enumerate(aliases):
    P=(sig*pG+2*pi*al)/L;j=find(q0,P,t);dst=slice(4*j,4*j+4);amp=A2[sig][g]
    Hv=sum(Ga@(1j*np.sin(q0[i]+P[i]/2)*gam[i]-np.cos(q0[i]+P[i]/2)*I)*np.exp(-.5j*P[i])*(-amp[i])for i in range(4))
    H2[dst,sl]+=Hv
Hc=block_diag(*Hc)
assert max(np.max(abs(H1-H1.conj().T)),np.max(abs(H2-H2.conj().T)))<1e-12
e,U=eigh(H0);pos=np.where(e>0)[0];neg=np.where(e<0)[0]
h=U.conj().T@H1@U;h2=U.conj().T@H2@U
delta=e[:,None]-e[None,:]; f=(e>0).astype(float);F1=np.divide(f[:,None]-f[None,:],delta,out=np.zeros_like(delta),where=abs(delta)>1e-12)
P0=U[:,pos]@U[:,pos].conj().T;P1=U@(F1*h)@U.conj().T
T=np.zeros_like(H0)
for A,B,sgn in [(pos,neg,1),(neg,pos,-1)]:
 d=e[A][None,:]-e[B][:,None]
 T[np.ix_(B,B)]+=sgn*(h[np.ix_(B,A)]/d)@(h[np.ix_(A,B)]/d.T)
 d=e[A][:,None]-e[B][None,:]
 T[np.ix_(A,B)]+=sgn*((h[np.ix_(A,B)]/d)@h[np.ix_(B,B)])/d
 T[np.ix_(B,A)]+=sgn*(h[np.ix_(B,B)]@(h[np.ix_(B,A)]/d.T))/d.T
P2=U@(F1*h2+2*T)@U.conj().T
epH=np.max(abs(P2-P2.conj().T));epP=np.max(abs(P2-P0@P2-P2@P0-2*P1@P1))
print('P identities hermitian',epH,'second projection',epP);assert max(epH,epP)<1e-11
Fp=np.array([4*j+i for j in range(3*Rn) for i in [0,1]])
Gm=np.array([4*j+i for j in range(3)for i in [2,3]])
IdF=np.eye(nF);IdG=np.eye(nG)
def parts(S,order):
 af=np.vstack([IdF[Fp] if not order else np.zeros((len(Fp),nF)),S[Gm]])
 ag=np.vstack([S.conj().T[Fp],IdG[Gm] if not order else np.zeros((len(Gm),nG))])
 return np.concatenate([af,ag],axis=1),ag
R=[];M=[];N=[]
for j,S in enumerate([S0,S1,S2]):
 r,a=parts(S,j);R.append(r);M.append((IdG-Hc)@a.conj().T);N.append(a@Hc)
Q=[block_diag(P0,IdG-Hc),block_diag(P1,np.zeros_like(Hc)),block_diag(P2,np.zeros_like(Hc))]
Z=[]
for n in range(3):
 z=0
 for a,b,c in it.product(range(n+1),repeat=3):
  if a+b+c==n:z+=factorial(n)/factorial(a)/factorial(b)/factorial(c)*R[a]@Q[b]@R[c].conj().T
 Z.append(z)
Gi=np.linalg.inv(Z[0]);G=[Gi,-Gi@Z[1]@Gi,2*Gi@Z[1]@Gi@Z[1]@Gi-Gi@Z[2]@Gi]
Y=[]
for n in range(3):
 y=0
 for a,b,c in it.product(range(n+1),repeat=3):
  if a+b+c==n:y-=factorial(n)/factorial(a)/factorial(b)/factorial(c)*M[a]@G[b]@N[c]
 Y.append(y)
print('Y0',np.linalg.norm(Y[0]),'Z gap',np.linalg.eigvalsh(Z[0])[0],'Y2 central norm',np.linalg.norm(Y[2][4:8,4:8]),flush=True)

if formal_zero:
 axial=[-np.trace(g[:2,2:].conj().T@Y[2][4:6,6:8])/6 for g in gam]
 print('raw axial / h², unhalved basis, two charged adjoint channels',axial,flush=True)
 print('RESULT_JSON '+json.dumps({'helicity':int(os.environ.get('HEL_SIGN','1')),'axial':[[float(z.real),float(z.imag)]for z in axial],'Cdiag':float(C2[0,0].real),'Coff':float(abs(C2[0,1])),'Cdiagdiff':float(abs(C2[0,0]-C2[1,1]))}),flush=True)
assert np.linalg.norm(Y[0])<1e-11 and np.linalg.eigvalsh(Z[0])[0]>0
def evalY(eps):
 H=H0+eps*H1+.5*eps**2*H2
 _,V=eigh(H,subset_by_index=[nF//2,nF-1]);P=V@V.conj().T
 q=block_diag(P,IdG-Hc);r,a=parts(S0+eps*S1+.5*eps**2*S2,0)
 z=r@q@r.conj().T
 return -(IdG-Hc)@a.conj().T@np.linalg.solve(z,a@Hc)
errs=[];abserrs=[]
for ep in [.005,.0025,.00125]:
 yp=evalY(ep);ym=evalY(-ep);fd=(yp+ym-2*Y[0])/ep**2
 rel=np.linalg.norm(fd[4:8,4:8]-Y[2][4:8,4:8])/max(1e-15,np.linalg.norm(Y[2][4:8,4:8]))
 print('FD',ep,'central abs err',np.max(abs(fd[4:8,4:8]-Y[2][4:8,4:8])),'relative',rel,flush=True);errs.append(rel);abserrs.append(np.max(abs(fd[4:8,4:8]-Y[2][4:8,4:8])))

if formal_zero and not helical:assert np.linalg.norm(Y[2][4:8,4:8])<1e-10 and max(abserrs)<1e-8
else:assert errs[-1]<1e-4 and errs[0]/errs[1]>3.8 and errs[1]/errs[2]>3.8
