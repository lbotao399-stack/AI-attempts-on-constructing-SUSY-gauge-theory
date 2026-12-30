"""Selected-momentum ideal gauge/occupied alias diagnostics. No physical coefficient."""
import numpy as np,itertools as it
from math import pi
from pathlib import Path
import runpy
# Existing literal gamma/sign helper, required at this path or supply alternative.
import sys
helper=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('check_overlap_q_hessian.py')
m0=runpy.run_path(str(helper))
Gamma=m0['Gamma']; gamma=m0['G']; I=m0['I']; spec=m0['spec']
L=3; J=6; Nc=32; d=(2*J+6)*L+1; kappa=1.; ms=J-1
r=np.array(list(it.product(range(-(L//2),L//2+1),repeat=4)))
al=r.copy(); R=len(r); perms=list(it.permutations(range(4)))
coord={tuple(z):i for i,z in enumerate(r)}
def box(z,n):
 return np.mean(np.exp(1j*np.arange(-(n//2),n//2+1)[:,None]*z),axis=0)
def block(p):
 k=(p+2*np.pi*al)/L
 q=np.exp(1j*k)-1; qp=np.exp(1j*p)-1
 w=box(k.reshape(-1),L).reshape(R,4)**J
 u=box(k.reshape(-1),d).reshape(R,4)
 b=np.prod(w,axis=1);e=np.exp(1j*np.arange(L)[:,None,None]*k[None]).sum(axis=0)
 psi=np.zeros((R,4),complex)
 for perm in perms:
  for t,i in enumerate(perm):
   pred=perm[:t];succ=perm[t+1:]
   bef=np.prod(u[:,pred],axis=1) if pred else np.ones(R)
   aft=np.prod(w[:,succ],axis=1) if succ else np.ones(R)
   rr=np.divide(u[:,i]-1,q[:,i],out=np.zeros(R,complex),where=np.abs(q[:,i])>1e-11)
   tt=np.divide(u[:,i]-w[:,i],q[:,i],out=np.zeros(R,complex),where=np.abs(q[:,i])>1e-11)
   psi[:,i]+=bef*(tt*aft-rr)/len(perms)
 Q=np.concatenate([L**-2*(np.diag(b[a]*e[a])+np.outer(qp,psi[a]))for a in range(R)],axis=1)
 gauge=max(np.linalg.norm(Q[:,4*a:4*a+4]@q[a]-L**-2*qp)for a in range(R))
 K=np.zeros((4*R,4*R),complex);D=np.zeros((6*R,4*R),complex)
 for a in range(R):
  T=np.zeros((6,4),complex)
  for j,(i,kj) in enumerate(it.combinations(range(4),2)):
   T[j,i]=-q[a,kj];T[j,kj]=q[a,i]
  D[6*a:6*a+6,4*a:4*a+4]=T;K[4*a:4*a+4,4*a:4*a+4]=T.conj().T@T
 V=(L**-2)*np.exp(1j*r@k.T); U=np.kron(V,np.eye(4))
 def solve(order):
  bad=set()
  for z in r:
   if not np.any(z):continue
   i=next(i for i in order[::-1] if z[i]!=0)
   parent=z.copy();parent[i]-=np.sign(z[i]);base=parent if z[i]>0 else z
   bad.add(4*coord[tuple(base)]+i)
  assert len(bad)==R-1
  live=[i for i in range(4*R)if i not in bad];B=U.conj().T[:,live]
  H=B.conj().T@(K+kappa*Q.conj().T@Q)@B
  C=B@np.linalg.solve(H,B.conj().T)
  return np.linalg.eigvalsh(H)[0],D@C@D.conj().T,Q@C@Q.conj().T
 g1,c1,q1=solve([0,1,2,3]);g2,c2,q2=solve([3,2,1,0])
 err=max(np.max(np.abs(c1-c2)),np.max(np.abs(q1-q2)))
 unit=np.max(np.abs(U.conj().T@U-np.eye(4*R)))
 print('GAUGE',p.round(6),'gradient',gauge,'gaps',g1,g2,'curvature_tree_error',np.max(np.abs(c1-c2)),'predictor_tree_error',np.max(np.abs(q1-q2)),'alias_unitarity',unit)
 assert gauge<1e-12 and min(g1,g2)>0 and err<1e-11 and unit<1e-12
for p in [np.zeros(4),2*pi/Nc*np.array([1,0,0,0]),2*pi/Nc*np.arange(1,5)]:block(p)
# Exact flat spin aliases and occupied graph
plus=np.where(np.diag(Gamma)>0)[0];minus=np.where(np.diag(Gamma)<0)[0]
def w(k,n=L,m=ms):
 return np.mean(np.exp(1j*np.arange(-(n//2),n//2+1)[:,None]*np.asarray(k).reshape(1,-1)),axis=0).reshape(np.asarray(k).shape)**m
for p in [pi/Nc*np.ones(4),pi/Nc*np.array([1,3,5,7])]:
 k=(p+2*pi*al)/L;f=L**-.5*np.prod(w(k),axis=1)
 P=np.zeros((4*R,4*R),complex);e,proj=spec(k)
 for l in range(R):P[4*l:4*l+4,4*l:4*l+4]=proj[1][l]
 W=3-np.sum(np.cos(k),axis=1);v=np.sum(f[:,None]**2*np.sin(k)/(e+W)[:,None],axis=0)
 H=(I+Gamma@((1-v@v)*I+2j*np.einsum('i,ijk->jk',v,gamma))/(1+v@v))/2
 S=np.concatenate([x*I for x in f],axis=1)
 Fp=np.array([4*l+i for l in range(R) for i in plus]);AF=np.vstack([np.eye(4*R)[Fp],S[minus]])
 AG=np.vstack([S.conj().T[Fp],I[minus]]);Z=AF@P@AF.conj().T+AG@(I-H)@AG.conj().T
 Y=-(I-H)@AG.conj().T@np.linalg.solve(Z,AG@H)
 print('SPIN',p.round(6),'Hproj_err',np.linalg.norm(H@H-H),'gap',np.linalg.eigvalsh(Z)[0],'flat Y norm',np.linalg.norm(Y))
 assert np.linalg.norm(Y)<1e-11 and np.linalg.eigvalsh(Z)[0]>0
# Scalar path jets vs explicit centered convolution, all 24 orders
weights=np.ones(1)
for _ in range(ms):weights=np.convolve(weights,np.ones(L)/L)
offs=np.arange(-len(weights)//2+1,len(weights)//2+1)
assert len(offs)==len(weights)
rr=np.array(list(it.product(offs,repeat=4)));ww=np.prod(weights[(rr-offs[0])],axis=1)
q=np.array([.13,-.41,.22,.36]);k=np.array([.19,.24,-.36,.33]);l=np.array([-.29,.43,.21,-.37])
def direct_I(k,mu,perm):
 a=perm.index(mu);bef=perm[:a]
 return np.exp(1j*(rr[:,bef]@k[list(bef)] if bef else np.zeros(len(rr))))*np.expm1(1j*k[mu]*rr[:,mu])/np.expm1(1j*k[mu])
def s1_formula(mu):
 out=0j
 for perm in perms:
  a=perm.index(mu);bef=perm[:a];aft=perm[a+1:]
  out+=(w(q[mu]+k[mu])-w(q[mu]))/np.expm1(1j*k[mu])*(np.prod(w(q[list(bef)]+k[list(bef)])) if bef else 1)*(np.prod(w(q[list(aft)])) if aft else 1)
 return out/24
def s2_formula(mu,nu):
 out=0j
 for perm in perms:
  tot=1+0j
  for j in range(4):
   z=q[j]+k[j]*(perm.index(j)<perm.index(mu))+l[j]*(perm.index(j)<perm.index(nu))
   if j==mu==nu:tot*=(w(z+k[j]+l[j])-w(z+k[j])-w(z+l[j])+w(z))/(np.expm1(1j*k[j])*np.expm1(1j*l[j]))
   elif j==mu:tot*=(w(z+k[j])-w(z))/np.expm1(1j*k[j])
   elif j==nu:tot*=(w(z+l[j])-w(z))/np.expm1(1j*l[j])
   else:tot*=w(z)
  out+=tot
 return out/24
ww=ww*np.exp(1j*rr@q)
for mu in [0,2]:
 z1=sum(np.sum(ww*direct_I(k,mu,p))for p in perms)/24
 err=np.abs(z1-s1_formula(mu));print('S1',mu,err);assert err<1e-11
 for nu in [0,3]:
  z2=sum(np.sum(ww*direct_I(k,mu,p)*direct_I(l,nu,p))for p in perms)/24
  err=np.abs(z2-s2_formula(mu,nu));print('S2',mu,nu,err);assert err<1e-11
