from pathlib import Path
import sys,json
from hashlib import sha256
from fractions import Fraction as F
import numpy as np
ap=Path('/tmp/susy-near-zero-archive.FvCEaK')
pin={'ward_sample.py':'888cec547a95f981cd3a5c0354cffbf869ae9494aabff84e66dbe8b682046a5d','wilson_gauge.py':'fabb8375936d438db9a049852797ba37261e5b5bb55451ccdc4399c04bb8dc9e'}
for p,h in pin.items():assert sha256((ap/p).read_bytes()).hexdigest()==h
sys.path.insert(0,str(ap))
from ward_sample import GAMMA, PROJECTORS, shifts, hop
from wilson_gauge import geometry
from scipy.linalg import block_diag
N=6;geo=geometry(N);X=geo[0];N0=len(X)
site=lambda p:np.ravel_multi_index(tuple(p),(6,)*4)
x0,y0=site((4,3,2,2)),site((4,3,2,3))
I=np.eye(4)
pp,pm=PROJECTORS[6],PROJECTORS[7]
L=block_diag(np.kron(pp,np.eye(3)),np.kron(pm,np.eye(3)))
R=block_diag(np.kron(pm,np.eye(3)),np.kron(pp,np.eye(3)))
# Genuine deterministic volume-wide original free AP Fourier columns.
freq=np.array(list(np.ndindex((6,)*4)),dtype=float)
freq[:,0]+=.5
p=2*np.pi*freq/N
ip=np.einsum('ps,sab->pab',np.sin(p),GAMMA)
w=4-np.cos(p).sum(axis=1)
D0=(w[:,None,None]*I-ip*1j)/(w*w+np.sum(np.sin(p)**2,axis=1))[:,None,None]
def column(o):
 E=(np.exp(-1j*np.einsum('pk,k->p',p,X[o],optimize=False))[:,None,None]*D0).reshape(6,6,6,6,4,4)
 FT=np.fft.ifftn(E,axes=(0,1,2,3)).reshape(N0,4,4)
 return np.exp(1j*np.pi*X[:,0]/N)[:,None,None]*FT
H=np.concatenate([np.einsum('xab,ij->xaibj',column(o),np.eye(3)).reshape(N0,12,12)for o in (x0,y0)],axis=2)
z=np.zeros((N0,4));z[:,0]=1
u=np.repeat(z[:,None,:],4,axis=1)
walk,rot=shifts(u,geo)
rhs=np.zeros((N0,12,24),dtype=complex);rhs[x0,:,:12]=np.eye(12);rhs[y0,:,12:]=np.eye(12)
err=4*H+hop(H.reshape(N0,4,3,24),walk,rot).reshape(N0,12,24)-rhs
r=float(np.linalg.norm(err));assert r<1e-11
# Bound mathematical residual via explicit sparse stencil float operations.
# Eighteen sums of dyadic complex integer/half coefficients per entry
# is generous (projector rows at most 2, rot is ±I). Frobenius error
# < gamma64 (4+8 sqrt2)*||H||F + roundoff norm; upper < 1e-10.
assert float(np.linalg.norm(H))<20
uu=F(1,2**53); gm=64*uu/(1-64*uu)
rad=2*(F('1e-11')+gm*F(16)*20+F('1e-12'))
assert rad<F('1e-10')
# Actual R H L compressed; all projection coefficients exact dyadic.
K=np.einsum('ij,jk,kl->il',R,np.concatenate((H[x0],H[y0]),axis=0),L,optimize=False)
n=float(np.linalg.norm(K,ord='fro'))
print('true free AP complete x post-rotation native residual',r,'K fro',n,'cert column error',float(rad))
T=np.concatenate((H[x0],H[y0]),axis=0)
# Exact rational endpoint multiplication: original projector entries
# are complex dyadic (0, real half, imaginary half).
# verify exact arithmetic on both real/imag lanes of each projector product.
def cm(a,b):
 return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
at=lambda z:(F(float(z.real)),F(float(z.imag)))
R0,L0,T0=[list(map(lambda row:list(map(at,row)),M))for M in (R,L,T)]
nn=F(0)
for i in range(24):
 for j in range(24):
  aa=F(0); bb=F(0)
  for k in np.flatnonzero(R[i]):
   for l in np.flatnonzero(L[:,j]):
    a,b=cm(cm(R0[i][k],T0[k][l]),L0[l][j]);aa+=a;bb+=b
  nn+=aa*aa+bb*bb
upper=F('.051')
assert nn<(upper-rad)**2
assert 2*upper<1
o=dict(scope='actual AP free field x link, geometry x=U3(4,3,2,2), full original stencil negative temporal seam, no physical sign',
 n=n,r=r,K_upper=str(upper),error=str(rad),pins=pin)
Path('e07_kl_free_wide_link_complement.json').write_text(json.dumps(o,indent=2))
