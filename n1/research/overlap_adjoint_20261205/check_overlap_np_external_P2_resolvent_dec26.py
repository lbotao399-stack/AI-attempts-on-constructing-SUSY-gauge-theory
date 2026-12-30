#!/usr/bin/env python3
"""Spin-only free AP resolvent quadrature for ordered external overlap P2.
No continuum or physical-current claim. Periodic transverse gauge covariance
with harmonic removal. Uses O(V) storage and O(Nquad V log V) per pair.
"""
import numpy as np,itertools, argparse
p=argparse.ArgumentParser();p.add_argument('--shape',default='2,2,2,4');p.add_argument('--sep',type=int,default=1);p.add_argument('--quad',type=int,default=128);p.add_argument('--check',action='store_true');a=p.parse_args()
shape=tuple(map(int,a.shape.split(',')));V=np.prod(shape);sites=list(itertools.product(*(range(n) for n in shape)));ix={x:i for i,x in enumerate(sites)};planes=list(itertools.combinations(range(4),2));dims=np.array(shape)
sigma=np.array([[[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]]],complex);e2=np.eye(2);z=np.zeros((2,2));e4=np.eye(4);G=[np.block([[z,-1j*s],[1j*s,z]])for s in sigma]+[np.block([[z,e2],[e2,z]])];eps=np.array([[0,1],[-1,0]]);Ci=np.block([[eps,z],[z,-eps]]);ch=np.diag([1,1,-1,-1])
coords=np.stack(np.indices(shape),axis=-1);kp=2*np.pi*coords/dims;ap=kp+np.pi/dims;tw=np.exp(1j*np.pi*np.sum(coords/dims,axis=-1));h=np.einsum('...,...ij->...ij',(3-np.sum(np.cos(ap),axis=-1)),np.broadcast_to(ch,shape+(4,4))).astype(complex)
for mu in range(4):h+=1j*np.sin(ap[...,mu])[...,None,None]*(ch@G[mu])
omega=np.sqrt((3-np.sum(np.cos(ap),axis=-1))**2+np.sum(np.sin(ap)**2,axis=-1));D=(e4+ch@h/omega[...,None,None])/2;Di=np.linalg.inv(D)
assert np.min(omega)>=1-1e-12
axes=(0,1,2,3)
def mul(M,v):return np.einsum('...ij,...jk->...ik',M,v,optimize=True)
def fftop(M,v):
 w=np.fft.fftn(v/tw[...,None,None],axes=axes);return np.fft.ifftn(mul(M,w),axes=axes)*tw[...,None,None]
def inv(v):return fftop(Di,v)
fs=[];bs=[]
for mu in range(4):
 f=np.ones(shape);b=np.ones(shape);sl=[slice(None)]*4;sl[mu]=-1;f[tuple(sl)]=-1;sl[mu]=0;b[tuple(sl)]=-1;fs.append(f);bs.append(b)
cf=[ch@(g-e4)/2 for g in G];cb=[ch@(g+e4)/2 for g in G]
def Hfield(A,v,odd=True):
 out=np.zeros_like(v)
 for mu in range(4):
  f=np.roll(v,-1,axis=mu)*(fs[mu]*A[...,mu])[...,None,None]
  b=np.roll(v,1,axis=mu)*(bs[mu]*np.roll(A[...,mu],1,axis=mu))[...,None,None]
  out+=cf[mu]@f+(cb[mu]@b if odd else -cb[mu]@b)
 return out
# gauge linear clover rows represented on links, no gauge-fixing dense diagonalization.
def nb(x,m,d=1):y=list(x);y[m]=(y[m]+d)%shape[m];return tuple(y)
def leaves(m,n):return [[(m,1),(n,1),(m,-1),(n,-1)],[(n,1),(m,-1),(n,-1),(m,1)],[(m,-1),(n,-1),(m,1),(n,1)],[(n,-1),(m,1),(n,1),(m,-1)]]
def linearclover(x):
 M=np.zeros((6,)+shape+(4,))
 for j,(m,n) in enumerate(planes):
  for path in leaves(m,n):
   u=x
   for mu,sgn in path:
    v=nb(u,mu,sgn);M[(j,)+(u if sgn==1 else v)+(mu,)]-=sgn*.25;u=v
 return M
w=1-np.exp(1j*kp);w2=np.sum(abs(w)**2,axis=-1);cov=np.zeros(shape+(4,4),complex);mask=w2>1e-14;cov[mask]=(np.eye(4)-w[mask,...,None]*w[mask,None,:].conj()/w2[mask,None,None])/w2[mask,None,None]
def gaugev(F): return np.fft.ifftn(np.einsum('...ij,...j->...i',cov,np.fft.fftn(F,axes=axes)),axes=axes).real
x=(0,0,0,0);y=(0,0,0,a.sep);LX=linearclover(x);LY=linearclover(y);ux=[gaugev(f)for f in LX];uy=[gaugev(f)for f in LY]
# charge-conjugation column at y, free inverse on input as in P2ordered.
init=np.zeros(shape+(4,4),complex);init[y]=Ci;right=inv(init)
# Theta quadrature is periodic with period pi for the transformed derivative integrands.
def make_M(theta):
 co=np.cos(theta);si=np.sin(theta);return (co*h+1j*si*e4)/(omega[...,None,None]**2*co**2+si**2)
theta=-np.pi/2+np.pi*(np.arange(a.quad)+.5)/a.quad
ms=[make_M(t) for t in theta]
def S1(A,v):
 out=np.zeros_like(v)
 for M in ms:out-=fftop(M,Hfield(A,fftop(M,v)))
 return out/a.quad
def S2(u,v,X):
 out=np.zeros_like(X)
 for t,M in zip(theta,ms):
  r=fftop(M,X)
  out+=np.cos(t)*fftop(M,Hfield(v,fftop(M,Hfield(u,r))))-fftop(M,Hfield(u*v/2,r,False))
 return out/a.quad
def D1(A,v):return ch@S1(A,v)/2
K=np.zeros((6,4),complex);J=K.copy()
for k,(m,n) in enumerate(planes):
 gg=G[m]@G[n];K[k,0]=(gg@Ci)[0,0];J[k]=sum((G[u]@Ci)[1,3]*(gg@G[u])[1]for u in range(4))
# Reuse I D1u I C columns for each nonzero u.
res=0j
for i,u in enumerate(ux):
 if np.linalg.norm(u)<1e-13:continue
 p1u=inv(D1(u,right))
 for j,v in enumerate(uy):
  if np.linalg.norm(v)<1e-13:continue
  P2=inv(ch@S2(u,v,right)/2-D1(v,p1u))[x]
  res+=6*K[i]@P2@J[j]
print('shape',shape,'sep',a.sep,'quad',a.quad,'external P2 ordered contribution',res)
if a.check:
 assert shape==(2,2,2,4) and a.sep==1
 expect=-.0002593647508332017
 assert abs(res-expect)<2e-12,(res,expect)
 print('PASS dense independently derived ordered external P2',abs(res-expect))
