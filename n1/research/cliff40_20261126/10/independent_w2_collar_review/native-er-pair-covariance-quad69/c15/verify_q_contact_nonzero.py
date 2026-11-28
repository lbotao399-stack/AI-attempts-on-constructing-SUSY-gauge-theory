from pathlib import Path
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
import numpy as np
P=Path(__file__).resolve().parent
src=(P/'verify_c15_star_projected_green.py').read_bytes()
assert sha256(src).hexdigest()=='27c85a702bb2b82fa8e807a222f95d5544c0689061c2d9e3afd77b77e35cd238'
# Reuse exact native AP charged stencil proposal, but replace RHS by all 64 original coarse spin sources.
a=src.decode().split('Y=green(b)')[0]
env={'__file__':str(P/'verify_c15_star_projected_green.py')}
exec(compile(a,'<native-source-anchor>','exec'),env)
q,R,qf,GAM,N,XC,SC,ix,shape,aps,I=(env[k] for k in ('q','R','qf','gam','N','xs','cs','ix','sh','s','I'))
SCALE=2**42; K=64
def gl(M,U,V):
 ar=np.asarray(M.real,dtype='int64');ai=np.asarray(M.imag,dtype='int64')
 return ar@U-ai@V, ar@V+ai@U
# All output integer certificate below is independent of numerical inverse candidate quality.
def mul(A,B):return np.einsum('ik,kj->ij',A,B,optimize=False)
with np.errstate(all='raise'):
 A=np.eye(K,dtype='complex128')+np.einsum('cx,xak->cak',qf,R,optimize=False).reshape(K,K)
 X=np.linalg.solve(A.T,R.reshape(N*4,K).T).T.reshape(N,4,K)
assert np.isfinite(X).all() and np.max(np.abs(X))<4
XR=np.rint(X.real*SCALE).astype('int64'); XI=np.rint(X.imag*SCALE).astype('int64')
R0=(4*2592-1)*XR; I0=(4*2592-1)*XI
idx=np.arange(N).reshape(shape)
for axis,g in enumerate(GAM):
 for direction in (-1,1):
  ds=np.roll(idx,-direction,axis=axis).ravel()
  M=aps*aps[ds] if axis==0 else 1
  u,v=gl(-1296*(I-direction*g),XR[ds],XI[ds])
  R0+=M*u;I0+=M*v
for Xr,res in [(XR,R0),(XI,I0)]:
 tmp=q@Xr.reshape(N,-1)
 res+=32*(q.T@tmp).reshape(N,4,-1)
rhs=(q.T[:,:,None,None]*I[None,None,:,:]).transpose(0,2,1,3).reshape(N,4,K)
error=F(int(np.max(np.abs(R0-(2592//9)*SCALE*rhs)))+int(np.max(np.abs(I0))),2592*SCALE)
g0=F(1295,2592)
# Full RHS 5184 x 64, sqrt=576; absolute complex through abs Re+abs Im.
delta=576*error/g0
assert delta<F(1,10**6)
# Q-dot = Bdot times real adjoint generator J.  In j/k colors J=[[0,-1],[1,0]].
# Bdot has actual 2/9 times likelihood of hitting +axis2 as step two following +axis1.
b=np.zeros((16,N),dtype='int64')
for d in product((-1,0,1),repeat=4):
 if d[1:3]==(1,1):
  l=sum(i!=0 for i in d); u=ix[tuple(i%6 for i in d)]
  sign=int(q[0,u]);assert sign in (-1,1)
  b[0,u]=sign*(24//(l*(l-1)))
assert set(map(int,b[0]))=={-12,-4,-2,0,2,4,12} or np.count_nonzero(b[0])==9
assert np.count_nonzero(b[0])==9
def cq(a,z):return (a@z.reshape(N,-1)).reshape(K,K)
U=108*SCALE
sr=np.eye(K,dtype='int64')*U-12*cq(q,XR); si=-12*cq(q,XI)
br=cq(b,XR); bi=cq(b,XI)
# Q G Bdot^T = Gamma5_c (Bdot G Q^T)^dag Gamma5_c; exactly physical Gamma5 exchange.
gam5=GAM[0]@GAM[1]@GAM[2]@GAM[3]
assert np.array_equal(gam5@gam5,I) and np.array_equal(gam5,np.rint(gam5.real))
g5=np.kron(np.eye(16,dtype='int64'),np.asarray(gam5.real,dtype='int64'))
cr=g5@br.T@g5; ci=-g5@bi.T@g5
# Charged J block of dot S_Q = -S B + B' S; real-real and imaginary-imag exact Gaussian products.
# Original C in this spin basis: check real skew charge through all four Clifford generators.
C=np.asarray((GAM[0]@GAM[2]).real,dtype='int64')
assert np.array_equal(C.T,-C) and np.array_equal(C@C,-I)
assert all(np.array_equal(C@g,-g.T@C) for g in GAM)
CC=np.kron(np.eye(16,dtype='int64'),C)
# Contract C first.  J_{j,k}=-1 and exp(-chi^T C S chi/2) contributes an additional minus.
sr,si=CC@sr,CC@si
cr,ci=CC@cr,CC@ci
# S must stay uncontracted on right of B' before multiply; recover C^{-1} using C^2=-I.
rr,ii=-CC@sr,-CC@si
def dot(A,B,i,j):return sum(int(x)*int(y) for x,y in zip(A[i],B[:,j]))
def coeff(i,j):
 return F(-dot(sr,br,i,j)+dot(si,bi,i,j)+dot(cr,rr,i,j)-dot(ci,ii,i,j),U*U)
# Retain original site order, then color j before k, then spin. Candidate indices untrusted.
co=np.zeros((K,K))
with np.errstate(all='ignore'):
 co=-mul(sr/U,br/U)+mul(si/U,bi/U)+mul(cr/U,rr/U)-mul(ci/U,ii/U)
assert np.isfinite(co).all()
i,j=max(((i,j) for i in range(K) for j in range(K) if i//4<=j//4),key=lambda ij:abs(co[ij]))
val=coeff(i,j)
# ||S||<2; ||B||<1; ||S-Sr||<=delta and ||B-Br||<=delta.
# Each of the two products costs <4*delta with unit CC,Gamma5 factors.
safe=8*delta
print('exact original charged finite corner marked source derivative (Q-only)',i,j,float(val),float(safe))
assert val+safe<-F('0.006368') and val-safe>-F('0.006370')
print('PASS C source pair ordinal (coarse/spin)',(XC[i//4],i%4),(XC[j//4],j%4),'source sign',val>0)
