from fractions import Fraction as F
from itertools import product
import numpy as np
N=6**4; C=16; sh=(6,)*4; scale=2**42
xs=list(product(range(6),repeat=4)); cs=list(product(range(2),repeat=4)); ix={x:i for i,x in enumerate(xs)}
sites=[(0,0,0)]+[tuple(s%6 if i==a else 0 for i in range(3)) for a in range(3) for s in (-1,1)]
inds=[ix[(t,)+x] for t in (1,2) for x in sites]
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
phase=np.exp(-np.pi*1j*np.arange(6)/6).reshape((6,1,1,1,1,1))
sym=[]
for k in xs:
 mat=(4+m)*I.astype(complex)
 for a,g in enumerate(gam):
  u=np.exp((2*k[a]+(a==0))*1j*np.pi/6)
  mat-=(u*(I-g)+u.conjugate()*(I+g))/2
 sym.append(mat)
G=np.linalg.inv(np.array(sym))
def green(Y):
 v=np.fft.fftn(Y.reshape(sh+(4,-1))*phase,axes=(0,1,2,3)).reshape(N,4,-1)
 r=np.einsum("nij,njk->nik",G,v)
 return (np.fft.ifftn(r.reshape(sh+(4,-1)),axes=(0,1,2,3))*phase.conj()).reshape(N,4,-1)
def qapply(q,X): return np.einsum('ac,cbk->abk',q,X)
b=np.zeros((N,4,56),dtype=int)
for j,i in enumerate(inds): b[i,:,4*j:4*j+4]=I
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
  mask=np.where(np.array(xs)[:,0].reshape(N,1,1)==(5 if direction==1 else 0),-1,1) if a==0 else 1
  Rr,Ri=zmat(-1296*(I-direction*g),XR[dest],XI[dest])
  r0+=mask*Rr; w0+=mask*Ri
for Xr,res in [(XR,r0),(XI,w0)]:
 y=q@Xr.reshape(N,-1)
 res+=32*(q.T@y).reshape(N,4,-1) # 2592/81
error=F(int(np.max(np.abs(r0-2592*scale*b))+np.max(np.abs(w0))),2592*scale)
# max error -> vector Euclidean residual -> operator norm over eight columns.
entry_error=F(47,2592)
mat_err=error*72*8/entry_error
print('residual', error, 'matrix projected inverse error', float(mat_err))

# Exact integer Gram trace bound for the compressed inverse.
Hr=XR[inds].reshape(56,56).astype(object)
Hi=XI[inds].reshape(56,56).astype(object)
A=Hr.T@Hr+Hi.T@Hi
B=Hr.T@Hi-Hi.T@Hr
for _ in range(4):
 A,B=A@A-B@B,A@B+B@A
assert np.trace(B)==0
assert F(int(np.trace(A)),scale**32)<(F(2,5)-mat_err)**32
print("PASS exact compressed Wilson lift norm <2/5")
