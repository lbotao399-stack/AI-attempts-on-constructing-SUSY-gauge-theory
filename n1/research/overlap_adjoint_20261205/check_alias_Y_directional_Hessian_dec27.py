"""One gauge plane-wave directional occupied Y Hessian check, not CQC/physical coefficient."""
import numpy as np,itertools as it,runpy,sys
from scipy.linalg import block_diag,eigh
from pathlib import Path
from math import pi,factorial
helper=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('check_overlap_q_hessian.py')
mod=runpy.run_path(str(helper))
Ga=mod['Gamma'];gam=mod['G'];I=mod['I'];spec=mod['spec'];vert=mod['vert']
L=3;Nc=32;m=5;p0=pi/Nc*np.ones(4);pG=2*pi/Nc*np.array([1,0,0,0]);k=(pG+2*pi*np.array([0,1,0,0]))/L;mu=0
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
Hblocks=[]
for q in qall:
 w=3-np.cos(q).sum();Hblocks.append(Ga@(w*I+1j*np.einsum('i,ijk->jk',np.sin(q),gam)))
H0=block_diag(*Hblocks);H1=np.zeros_like(H0);H2=np.zeros_like(H0)
S0=np.zeros((nG,nF),complex);S1=np.zeros_like(S0);S2=np.zeros_like(S0);Hc=[]
for b,p in enumerate(ps):
 q=qs[b];ee,pp=spec(q);f=np.array([s0(x)for x in q]);v=np.sum(abs(f[:,None])**2*np.sin(q)/(ee+(3-np.cos(q).sum(1)))[:,None],axis=0)
 Hc.append((I+Ga@((1-v@v)*I+2j*np.einsum('i,ijk->jk',v,gam))/(1+v@v))/2)
 for l,q0 in enumerate(q):
  source=b*Rn+l;sl=slice(4*source,4*source+4)
  S0[4*b:4*b+4,sl]=s0(q0)*I
  for sig in [-1,1]:
   t=b+sig
   if not 0<=t<3:continue
   ka=sig*k;j=find(q0,ka,t);dst=slice(4*j,4*j+4)
   Hv=vert(q0[None],ka,mu)[0]*np.exp(-.5j*ka[mu])*(.5j)
   H1[dst,sl]+=Hv
   S1[4*t:4*t+4,sl]+=.5j*s1(q0,ka)*I
  for u,v in it.product([-1,1],repeat=2):
   t=b+u+v
   if not 0<=t<3:continue
   ka,kb=u*k,v*k;P=ka+kb;j=find(q0,P,t);dst=slice(4*j,4*j+4)
   ell=q0[mu]+P[mu]/2
   Hv=Ga@(1j*np.sin(ell)*gam[mu]-np.cos(ell)*I)*np.exp(-.5j*P[mu])*(-.25)
   H2[dst,sl]+=Hv
   S2[4*t:4*t+4,sl]+=-.25*s2(q0,ka,kb)*I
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
assert np.linalg.norm(Y[0])<1e-11 and np.linalg.eigvalsh(Z[0])[0]>0
def evalY(eps):
 H=H0+eps*H1+.5*eps**2*H2
 _,V=eigh(H,subset_by_index=[nF//2,nF-1]);P=V@V.conj().T
 q=block_diag(P,IdG-Hc);r,a=parts(S0+eps*S1+.5*eps**2*S2,0)
 z=r@q@r.conj().T
 return -(IdG-Hc)@a.conj().T@np.linalg.solve(z,a@Hc)
errs=[]
for ep in [.02,.01,.005]:
 yp=evalY(ep);ym=evalY(-ep);fd=(yp+ym-2*Y[0])/ep**2
 rel=np.linalg.norm(fd[4:8,4:8]-Y[2][4:8,4:8])/max(1e-15,np.linalg.norm(Y[2][4:8,4:8]))
 print('FD',ep,'central abs err',np.max(abs(fd[4:8,4:8]-Y[2][4:8,4:8])),'relative',rel,flush=True);errs.append(rel)
assert errs[-1]<1e-4 and errs[0]/errs[1]>3.8 and errs[1]/errs[2]>3.8
