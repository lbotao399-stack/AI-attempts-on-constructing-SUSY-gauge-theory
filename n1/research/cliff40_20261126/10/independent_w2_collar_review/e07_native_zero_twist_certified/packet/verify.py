import os
for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','VECLIB_MAXIMUM_THREADS'): os.environ[k]='1'
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import gmres as stock_gmres
import inspect
source=inspect.getsource(stock_gmres).replace("y @ v[:col+1, :]", "np.einsum('i,ij->j', y, v[:col+1, :])")
assert "y @ v" not in source
scope=dict(stock_gmres.__globals__); exec(source,scope); gmres=scope["gmres"]
from itertools import product
from pathlib import Path
from hashlib import sha256
from fractions import Fraction
import sys
def pin(path,expected): assert sha256(Path(path).read_bytes()).hexdigest()==expected
pin(sys.argv[1],'f6fd863f5af295a5a0a9d1cc5bf7423fd3c37e9ff6dda6311445c0c967c97850')
pin(sys.argv[2],'9c63317279d75f739fbdd8c7ade92a0da6f30ab1b3fe16a0d9f10f2d4573cbd9')
I2=np.eye(2,dtype=complex); O=np.zeros((2,2),complex)
sigma=[np.array([[0,1],[1,0]]),np.array([[0,-1j],[1j,0]]),np.diag([1,-1])]
gamma=[np.block([[I2,O],[O,-I2]])]+[np.block([[O,1j*s],[-1j*s,O]]) for s in sigma]
I=np.eye(4,dtype=complex)
for a,b in product(range(4),repeat=2): assert np.array_equal(gamma[a]@gamma[b]+gamma[b]@gamma[a],2*I*(a==b))
P=[[(I-g)/2,(I+g)/2] for g in gamma]
shape=(36,12,3,3); n=np.prod(shape)*4
idx=lambda x: 4*np.ravel_multi_index(x,shape)
rows=[];cols=[];vr=[];vi=[]; Q=64800; spin=range(4)
def block(x,y,B):
 for i,j in product(spin,repeat=2):
  v=B[i,j]
  if v:
   assert v.real==int(v.real) and v.imag==int(v.imag)
   rows.append(x+i); cols.append(y+j); vr.append(int(v.real)); vi.append(int(v.imag))
for x in product(*(range(k) for k in shape)):
 u=idx(x); block(u,u,(4*Q-25)*I)
 for mu in range(4):
  y=list(x); y[mu]=(x[mu]+1)%shape[mu];v=idx(tuple(y))
  c=-1 if mu==0 and x[0]==35 else 1
  # charge +: z=(3+4i)^2/25 on the first fine j (mu=2) link.
  s=(0,1,0,-1)[x[1]//3] if mu==2 and x[0]==12 and x[1]%3==0 and x[2]==x[3]==0 else 0
  phase=Q if not s else (Q//25)*(-7+24j*s)
  block(u,v,-c*phase*P[mu][0]);block(v,u,-c*phase.conjugate()*P[mu][1])
Ar=coo_matrix((np.array(vr,dtype=np.int64),(rows,cols)),shape=(n,n)).tocsr()
Ai=coo_matrix((np.array(vi,dtype=np.int64),(rows,cols)),shape=(n,n)).tocsr()
A=(Ar+1j*Ai)/Q
# Candidate bond (t0, +a, j=0,b=0), positive j hop
ix=idx((0,1,0,0));iy=idx((0,1,1,0))
U=np.zeros((n,4),complex); V=np.zeros((4,n),complex)
U[ix:ix+4,:2]=-2*P[2][0][:,:2]; U[iy:iy+4,2:]=-2*P[2][1][:,:2]
V[:2,iy:iy+4]=P[2][0][:2,:]; V[2:,ix:ix+4]=P[2][1][:2,:]
assert np.array_equal(U[ix:ix+4,:2]@V[:2,iy:iy+4],-P[2][0])
assert np.array_equal(U[iy:iy+4,2:]@V[2:,ix:ix+4],-P[2][1])
print(f'native charge+, Γ=unitarily equivalent Clifford, periodic spatial Bloch sector (0,0,0), N4dim={n}, nnz={A.nnz}',flush=True)
L=2**44
X=np.zeros((n,4),complex)
V2r=np.rint(2*V.real).astype(np.int64); V2i=np.rint(2*V.imag).astype(np.int64)
assert np.array_equal((V2r+1j*V2i)/2,V)
assert np.array_equal(np.einsum("ik,jk->ij",V,V.conj()),np.eye(4)/2)
epsilon=Fraction(118,10**13); radius=330*epsilon
assert radius<Fraction(390,10**11)
for j in range(4):
 sol,info=gmres(A,U[:,j],rtol=1e-12,atol=0,restart=100,maxiter=12)
 assert np.all(np.isfinite(sol))
 xr=np.rint(sol.real*L).astype(np.int64); xi=np.rint(sol.imag*L).astype(np.int64); X[:,j]=(xr+1j*xi)/L
 rowmax=int(np.max(np.asarray(np.abs(Ar).sum(axis=1)+np.abs(Ai).sum(axis=1))))
 assert rowmax*max(int(np.max(np.abs(xr))),int(np.max(np.abs(xi))))+Q*L<2**63
 rr=Ar@xr-Ai@xi-np.rint(U[:,j].real).astype(np.int64)*(Q*L)
 ri=Ai@xr+Ar@xi-np.rint(U[:,j].imag).astype(np.int64)*(Q*L)
 sq=sum(int(x)**2+int(y)**2 for x,y in zip(rr,ri))
 # Same native AP x>3/36, Taylor at 1/12 -> gap > 1/500
 t=Fraction(1,12); assert t*t/2-t**4/24-Fraction(1,2592)>Fraction(1,330)
 assert sq*epsilon.denominator**2<(Q*L*epsilon.numerator)**2
 hr=V2r@xr-V2i@xi; hi=V2i@xr+V2r@xi
 diagonal_im=Fraction(int(hi[j]),2*L)
 assert (diagonal_im < -radius) if j<2 else (diagonal_im > radius)
 print(f"H[{j},{j}] exact Im center {diagonal_im}; certified radius < {radius}",flush=True)
 print(f'RHS{j}: GMRES-einsum {info}; exact residual^2 numerator {sq}; denominator ({Q*L})^2; exact residual <1.18e-11; solve error <3.90e-9',flush=True)
assert np.linalg.norm(V)<2
print('Hcenter',np.einsum('ij,jk->ik',V,X),flush=True)

