#!/usr/bin/env python3
"""Sparse sign(H) matvec for actual all-AP adjoint overlap Wilson kernel.
Fixed admitted links computational check, **not** gauge integration. Exact-real approximation
bound in companion memo; floating evaluations below are diagnostics, not interval certificates.
"""
import os
for k in ('OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS'):os.environ[k]='1'
import itertools,time,json
import numpy as np
from scipy.sparse import coo_matrix, diags
from numpy.polynomial.chebyshev import chebinterpolate
G=np.array([[[0,0,0,-1j],[0,0,-1j,0],[0,1j,0,0],[1j,0,0,0]],[[0,0,0,-1],[0,0,1,0],[0,1,0,0],[-1,0,0,0]],[[0,0,-1j,0],[0,0,0,1j],[1j,0,0,0],[0,-1j,0,0]],[[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]]],complex)
S=np.array([[[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]]]);I2=np.eye(2); I4=np.eye(4)
def build(shape,seed):
 rng=np.random.default_rng(seed); sites=list(itertools.product(*(range(n) for n in shape))); idx={x:i for i,x in enumerate(sites)};n=12*len(sites); chir=np.tile(np.repeat([1,1,-1,-1],3),len(sites))
 ii=[];jj=[];vv=[];coords=np.arange(12)
 def block(i,j,A):
  a,b=np.nonzero(A);ii.extend(12*i+a);jj.extend(12*j+b);vv.extend(A[a,b])
 for i,x in enumerate(sites):
  block(i,i,3*np.eye(12))
  for mu in range(4):
   y=list(x);y[mu]=(y[mu]+1)%shape[mu];j=idx[tuple(y)];sgn=-1 if x[mu]==shape[mu]-1 else 1
   v=rng.normal(size=3);v/=np.linalg.norm(v);t=rng.uniform(-.00017,.00017);u=np.cos(t)*I2+1j*np.sin(t)*np.einsum('a,aij->ij',v,S)
   r=(np.einsum('aij,bji->ab',S,u@S@u.conj().T)/2).real
   # Actual near-trivial gauge links: every elementary face norm <4*.00017<1/960.
   block(i,j,sgn*np.kron((G[mu]-I4)/2,r));block(j,i,sgn*np.kron((-G[mu]-I4)/2,r.T))
 H=diags(chir,dtype=float)@coo_matrix((vv,(ii,jj)),shape=(n,n)).tocsr();H.eliminate_zeros();return H,chir

def cheb_sign(H,m=512):
 a=.5;b=169.;c=(a+b)/2;d=(b-a)/2
 coeff=chebinterpolate(lambda t:1/np.sqrt(c+d*t),m)
 # T=(H²−cI)/d. Clenshaw, no H² matrix materialization.
 def T(v):return (H@(H@v)-c*v)/d
 def sign(v):
  q=np.zeros_like(v);r=np.zeros_like(v)
  for ci in coeff[:0:-1]:
   p=2*T(q)-r+ci*v;r,q=q,p
  return H@(T(q)-r+coeff[0]*v)
 return sign

def check(shape):
 t=time.monotonic();H,ch=build(shape,948);btime=time.monotonic()-t
 herm=np.max(abs((H-H.conj().T).data),initial=0);assert herm<1e-13
 sg=cheb_sign(H);rng=np.random.default_rng(819);v=rng.normal(size=H.shape[0])+1j*rng.normal(size=H.shape[0]);v/=np.linalg.norm(v);t=time.monotonic();w=sg(v);stime=time.monotonic()-t
 unit=np.linalg.norm(sg(w)-v)
 D=lambda x:(x+ch*sg(x))/2
 gw=np.linalg.norm(ch*D(v)+D(ch*v)-2*D(ch*D(v)))
 err=None
 if H.shape[0]<=192:
  e,q=np.linalg.eigh(H.toarray());exact=q@(np.sign(e)*(q.conj().T@v));err=np.linalg.norm(w-exact);assert err<1e-10
 assert unit<1e-10 and gw<1e-10
 return dict(shape=shape,dimension=H.shape[0],nnz=H.nnz,csr_bytes=H.data.nbytes+H.indices.nbytes+H.indptr.nbytes,build_seconds=btime,sign_vector_seconds=stime,sign_squared_vector_defect=unit,GW_vector_defect=gw,dense_reference_vector_error=err,hermiticity=herm)

if __name__=='__main__':
 for sh in [(2,2,2,2),(4,4,4,4),(4,4,4,6)]:print(json.dumps(check(sh),sort_keys=True),flush=True)
