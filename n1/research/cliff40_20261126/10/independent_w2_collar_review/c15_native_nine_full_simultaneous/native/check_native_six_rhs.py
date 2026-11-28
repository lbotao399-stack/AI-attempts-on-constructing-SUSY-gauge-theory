import os
import numpy as np
from scipy.sparse.linalg import LinearOperator, bicgstab
from itertools import product,permutations
from pathlib import Path
from time import monotonic
N=6**4
xs=np.array(list(product(range(6),repeat=4)))
idx=np.arange(N).reshape((6,)*4)
cp=list(product((0,3),repeat=4))
def ix(x):return int(np.ravel_multi_index(tuple(np.asarray(x)%6),(6,)*4))
dest=np.array([np.roll(idx,-1,axis=a).ravel() for a in range(4)])
prev=np.array([np.roll(idx,1,axis=a).ravel() for a in range(4)])
ap=np.ones((4,N)); ap[0,xs[:,0]==5]=-1
I=np.eye(2); sx=np.array([[0,1],[1,0]]);sy=np.array([[0,-1j],[1j,0]]);sz=np.diag([1,-1])
gam=np.array([np.kron(sx,sx),np.kron(sx,sy),np.kron(sx,sz),np.kron(sy,I)])
C=gam[0]@gam[2]; B=gam[1]@gam[3]; g5=gam[0]@gam[1]@gam[2]@gam[3]
plus=(np.eye(4)+gam)/2;minus=(np.eye(4)-gam)/2
offs=list(product((-1,0,1),repeat=4))
paths=[list(permutations([(a,v) for a,v in enumerate(o) if v])) for o in offs]
ids=np.array([[ix(np.asarray(c)+o) for o in offs] for c in cp])
assert len(set(ids.flat))==N

def rot(axis,u):
 a=(1-u*u)/(1+u*u); b=2*u/(1+u*u)
 e=np.eye(3)[axis];K=np.array([[0,-e[2],e[1]],[e[2],0,-e[0]],[-e[1],e[0],0]])
 return np.eye(3)+2*a*b*K+2*b*b*(K@K)

def model(k):
 raw=np.broadcast_to(np.eye(3),(4,N,3,3)).copy();raw[0,xs[:,0]==1]=np.diag([1,-1,-1])
 # literal nonflat original within-cell non-tree edge and two unrestricted intercell edges
 for x,a,c,u in ([] if k==0 else [((0,1,0,0),2,k%3,1/(1200+100*k)),((1,0,0,0),0,(k+1)%3,k/7),((0,1,1,0),1,(k+2)%3,1/(3+k))]):
  raw[a,ix(x)]=rot(c,u)
 # anchor nontree inside chord-.003 cap; both other links cross centered cells
 if k: assert np.max(np.abs(raw[2,ix((0,1,0,0))]-np.eye(3)))>1e-5
 pla=raw[2,ix((0,1,0,0))] @ raw[3,ix((0,1,1,0))] @ raw[2,ix((0,1,0,1))].T @ raw[3,ix((0,1,0,0))].T
 if k: assert np.linalg.norm(pla-np.eye(3))>1e-5
 U=raw*ap[:,:,None,None]
 q=np.zeros((16,81,3,3))
 for cc,c in enumerate(cp):
  for oi,ps in enumerate(paths):
   for route in ps:
    a=np.asarray(c).copy(); T=np.eye(3)
    for axis,sgn in route:
     if sgn==1:
      T=T@U[axis,ix(a)];a[axis]+=1
     else:
      a[axis]-=1;T=T@U[axis,ix(a)].T
    q[cc,oi]+=T/(9*len(ps))
 def Q(X):return np.einsum('cxoi,cxsir->csor',q,X[ids],optimize=True)
 def Qt(Y):
  buf=np.einsum('cxoi,csor->cxsir',q,Y,optimize=True)
  out=np.empty((N,4,3,Y.shape[-1]),dtype=complex);out[ids]=buf
  return out
 def L(X):
  W=(4-1/2592)*X
  for a in range(4):
   W-= np.einsum('su,xco,xuor->xscr',minus[a],U[a],X[dest[a]],optimize=True)
   W-= np.einsum('su,xoc,xuor->xscr',plus[a],U[a,prev[a]],X[prev[a]],optimize=True)
  return W+Qt(Q(X))
 def Ld(X):
  return np.einsum('su,xucr->xscr',g5,L(np.einsum('su,xucr->xscr',g5,X)))
 return Q,Qt,L,Ld

def Cheby(L,Ld,b,n=160):
 a=.47**2;w=81.;cs=(w+a)/(w-a);f=lambda x:(w+a)/(w-a)*x-2/(w-a)*Ld(L(x))
 # solve on normal equations by direct scaled recurrence for x_n=(1-r_n)/H b'.
 h=Ld(b);x0=np.zeros_like(h);x1=2/(w+a)*h;tprev,t=1.,cs
 for k in range(1,n):
  tnext=2*cs*t-tprev; alpha=2*t/tnext;beta=tprev/tnext
  x2=alpha*(f(x1)+2/(w-a)*h)-beta*x0
  x0,x1,tprev,t=x1,x2,t,tnext
 return x1

def get_S(Q,Qt,Z,Y):
 V=(Y-Q(Z))[0]
 # only spin1 and spin2 columns explicitly consumed, spin3 restored using B partner.
 S=np.empty((4,3,4,3),dtype=complex)
 S[:,:,1,:]=V[:,:,:3]
 S[:,:,2,:]=V[:,:,3:]
 S[:,:,3,:]=np.einsum('ij,jab->iab',B,S[:,:,2,:].conjugate()) # input B row3 col2 = +1
 S[:,:,0,:]=np.einsum('ij,jab->iab',B,S[:,:,1,:].conjugate())
 return S

def moments(S):
 H=S[1,:,1,:].real;K=S[2,:,2,:].real;H=(H+H.T)/2;K=(K+K.T)/2
 A=np.einsum('su,ucvd->scvd',-C,S)
 M=A[0,:,2,:];R=A[0,:,3,:]
 T=np.trace(H);U=np.trace(K)
 bx=(T*T+2*np.trace(H@H))/15;by=(U*U+2*np.trace(K@K))/15;c=(2*T*U-np.trace(H@K))/15
 def p(M):return ((4*np.sum(np.abs(M)**2)-abs(np.trace(M))**2-np.sum(M*np.conj(M.T))).real/30)
 exact=np.array([p(M)+p(R),(bx+by-2*c)/4,(bx+by+2*c)/4,(T+U)/6])
 # Independent normalized full frame Gauss/trapezoid, not same closed contractions.
 ga,gw=np.polynomial.legendre.leggauss(5)
 vals=[]; ww=[]
 for a,b in zip(ga,gw):
  s=np.sqrt(1-a*a)
  for phi in range(8):
   p_=2*np.pi*phi/8; c_,s_=np.cos(p_),np.sin(p_)
   ej=np.array([s*c_,s*s_,a]); du=np.array([a*c_,a*s_,-s]);dv=np.array([-s_,c_,0])
   for psi in range(8):
    w=2*np.pi*psi/8;ek=np.cos(w)*du+np.sin(w)*dv
    uu=ej@H@ej; vv=ek@K@ek
    vals.append([abs(ej@M@ek)**2+abs(ej@R@ek)**2,((uu-vv)/2)**2,((uu+vv)/2)**2,(uu+vv)/2]);ww.append(b/128)
 ww=np.asarray(ww); assert abs(ww.sum()-1)<1e-14
 calc=ww@np.asarray(vals)
 assert np.max(np.abs(calc-exact))<2e-14
 return exact,np.max(np.abs(calc-exact))

for k in (0,1,2,3):
 t=monotonic();Q,Qt,L,Ld=model(k)
 Y=np.zeros((16,4,3,6),dtype=complex);Y[0,1,:,:3]=np.eye(3);Y[0,2,:,3:]=np.eye(3)
 rhs=Qt(Y)
 Z=Cheby(L,Ld,rhs)
 Aop=LinearOperator((N*12,N*12),matvec=lambda v:L(v.reshape(N,4,3,1)).reshape(-1),dtype=complex)
 direct=[]
 for r in range(6):
  y=rhs[...,r].reshape(-1)
  x,info=bicgstab(Aop,y,rtol=2e-11,atol=0,maxiter=500)
  assert info==0
  direct.append(x.reshape(N,4,3))
 V=np.stack(direct,axis=-1)
 rf=lambda Z: np.linalg.norm((L(Z)-rhs).reshape(-1,6),axis=0).max()
 ra,rb=rf(Z),rf(V)
 assert ra<2e-7 and rb<3e-11
 S1=get_S(Q,Qt,Z,Y);S2=get_S(Q,Qt,V,Y)
 diff=np.max(np.abs(S1-S2));assert diff<3e-7
 p1,r1=moments(S1);p2,r2=moments(S2)
 if k==0:
  for color,val in enumerate((.667775763970,.675771434151,.675771434151)):
   assert max(abs(S2[spin,color,spin,color]-val) for spin in range(4))<3e-9
 assert np.max(np.abs(p1-p2))<2e-7
 print(f'native nonflat {k} Cheby residual {ra:.4g} BiCGSTAB residual {rb:.4g} diff {diff:.4g} independent Haar max error {max(r1,r2):.4g} elapsed s {monotonic()-t:.2f}',flush=True)
 print('original pointwise raw P, N2, M2, M',*p2,flush=True)
