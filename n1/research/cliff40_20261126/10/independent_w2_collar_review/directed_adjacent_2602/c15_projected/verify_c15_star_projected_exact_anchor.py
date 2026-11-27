from fractions import Fraction as F
from itertools import product
import numpy as np
N=6**4; C=16; sh=(6,)*4; scale=2**42
xs=list(product(range(6),repeat=4)); cs=list(product(range(2),repeat=4)); ix={x:i for i,x in enumerate(xs)}
i=ix[(1,0,0,0)]; j=ix[(2,0,0,0)]
I=np.eye(4,dtype='int64')
sx=np.array([[0,1],[1,0]]); sy=np.array([[0,-1j],[1j,0]]); sz=np.diag([1,-1])
gam=[np.kron(sx,sx),np.kron(sx,sy),np.kron(sx,sz),np.kron(sy,np.eye(2,dtype=int))]
m=-1/2592
q=np.zeros((C,N),dtype='int64')
for k,c in enumerate(cs):
 for d in product((-1,0,1),repeat=4):
  x=tuple((3*a+b)%6 for a,b in zip(c,d))
  q[k,ix[x]]= -1 if c[0]==0 and d[0]==-1 else 1
qf=q/9
s=np.array([1,1,-1,-1,-1,-1],dtype=int)[np.array(xs)[:,0]].reshape(N,1,1)
sym=[]
for k in xs:
 mat=(4+m)*I.astype(complex)
 for a,g in enumerate(gam):
  u=np.exp(2j*np.pi*k[a]/6)
  mat-=(u*(I-g)+u.conjugate()*(I+g))/2
 sym.append(mat)
G=np.linalg.inv(np.array(sym))
def green(Y):
 v=np.fft.fftn((Y*s).reshape(sh+(4,-1)),axes=(0,1,2,3)).reshape(N,4,-1)
 r=np.einsum("nij,njk->nik",G,v)
 return s*np.fft.ifftn(r.reshape(sh+(4,-1)),axes=(0,1,2,3)).reshape(N,4,-1)
def qapply(q,X): return np.einsum('ac,cbk->abk',q,X)
b=np.zeros((N,4,8),dtype=int); b[i,:,:4]=I; b[j,:,4:]=I
qe=(qf.T[:,:,None,None]*I[None,None,:,:]).transpose(0,2,1,3).reshape(N,4,C*4)
R=green(qe)
Y=green(b)
S=np.eye(C*4)+qapply(qf,R).reshape(C*4,C*4)
X=Y-(np.einsum('ij,jk->ik',R.reshape(N*4,C*4),np.linalg.solve(S,qapply(qf,Y).reshape(C*4,-1)))).reshape(Y.shape)
XR,XI=(np.rint(v*scale).astype('int64') for v in (X.real,X.imag))
assert max(int(np.max(np.abs(XR))),int(np.max(np.abs(XI))))<=scale
def zmat(M,U,V):
 r=np.array(M.real,dtype='int64'); t=np.array(M.imag,dtype='int64')
 return r@U-t@V,r@V+t@U
r0=(4*2592-1)*XR; w0=(4*2592-1)*XI
idx=np.arange(N).reshape(sh)
for a,g in enumerate(gam):
 for direction in (-1,1):
  dest=np.roll(idx,-direction,axis=a).ravel()
  mask=s*s[dest] if a==0 else 1
  Rr,Ri=zmat(-1296*(I-direction*g),XR[dest],XI[dest])
  r0+=mask*Rr; w0+=mask*Ri
for Xr,res in [(XR,r0),(XI,w0)]:
 y=q@Xr.reshape(N,-1)
 res+=32*(q.T@y).reshape(N,4,-1) # 2592/81
error=F(int(np.max(np.abs(r0-2592*scale*b))+np.max(np.abs(w0))),2592*scale)
# max error -> vector Euclidean residual -> operator norm over eight columns.
entry_error=F(47,2592)
mat_err=error*72*3/entry_error
print('residual', error, 'matrix projected inverse error', float(mat_err))
M=np.concatenate((XR[[i,j]].reshape(8,8), XI[[i,j]].reshape(8,8)),axis=0)
delta=np.zeros((8,8),dtype=complex)
delta[:4,4:]=-(I-gam[0]); delta[4:,:4]=-(I+gam[0])
Dr,Di=zmat(delta,M[:8],M[8:])
Dr+=scale*np.eye(8,dtype=int)
from itertools import permutations
def mul(a,b):
 x,y=a;u,v=b; return (x*u-y*v,x*v+y*u)
zR=zI=0
for p in permutations(range(8)):
 sign=(-1)**sum(p[a]>p[b] for a in range(8) for b in range(a+1,8))
 z=(sign,0)
 for r,c in enumerate(p): z=mul(z,(int(Dr[r,c]),int(Di[r,c])))
 zR+=z[0]; zI+=z[1]
ratio=F(zR,scale**8)
# conservative Hadamard telescoping with exact column l1 bounds plus true Δ norm ≤2.
col=max(sum(abs(int(Dr[r,c]))+abs(int(Di[r,c])) for r in range(8)) for c in range(8))
deltaerr=2*mat_err
rad=8*deltaerr*(F(col,scale)+deltaerr)**7
print('ratio',float(ratio),'radius',float(rad), 'imag',float(F(zI,scale**8)))
assert abs(F(zI,scale**8))<=rad
assert F(90983,100000)<ratio-rad<ratio+rad<F(90985,100000)
