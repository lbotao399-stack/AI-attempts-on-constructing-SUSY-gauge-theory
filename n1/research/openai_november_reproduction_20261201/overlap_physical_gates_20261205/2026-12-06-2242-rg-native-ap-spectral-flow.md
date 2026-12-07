# N=12 rational seam (loose cap): native AP stencil and running spectral-flow diagnostic

> **Regulator-scope correction (Dec 7, 02:12 UTC):** the compact N=12 profile and all its unchanged copies pass only the looser Wilson-action cutoff checked in the diagnostic. They **do not** belong to the main physical gauge weight's support, which requires the fundamental operator norm `||1−U_p|| < 1/120`. All field-specific numerics and Green comparisons below are diagnostic for that loose profile, with no physical admissibility, score, or gate inference. General algebraic lemmas remain valid with their stated hypotheses. See [the scope correction](2026-12-07-0212-regulator-scope-correction.md).

The candidate is exactly the non-Abelian smoothed rational seam previously checked to be in the Wilson plaquette collar. The input construction is rational; the computation below evaluates its orthogonal adjoint links in Float64. The sparse native stencil was assembled with dimension 248832, 6009024 nonzeros and `maxabs(H_W-H_W^*)=0`. AP signs occur only in time-seam hoppings. Memory and time were bounded using sparse ARPACK around the low-real Wilson branch.

For the sign convention (H_W(M)=\gamma_5(D_W(0)-M)), every real eigenvalue (M_0) of the pre-mass Wilson Dirac matrix in (0,1) potentially supplies a spectral-flow crossing for the canonical M=1. The crossing derivative on its zero subspace is minus the compressed \(\gamma_5\). The overlap index \(-\operatorname{Tr}\operatorname{sign}H_W/2\) rises by one when a simple eigenvalue goes from positive to negative as M increases. At M<0 the index is zero: \(\Re D_W\ge 0\) so the interpolation between \(D_W-M\) and \(-M I\) is invertible and \(\gamma_5\)-Hermitian. ARPACK candidate eigenpairs and their residuals are finite numerical diagnostics, not a complete all-window real-spectrum count and not minimum overlap nullity.

Reproducer (Python/SciPy, invoke `OPENBLAS_NUM_THREADS=3 python -uB - DW`):
```python
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as la, time, sys
N=12; R=5; V=N**4; n=12*V
P=[np.array([[0,1],[1,0]]),np.array([[0,-1j],[1j,0]]),np.diag([1.,-1.])]
Z=np.zeros((2,2)); I=np.eye(2)
G=[np.block([[Z,-1j*p],[1j*p,Z]]) for p in P]+[np.block([[Z,I],[I,Z]])]
g5=G[0]@G[1]@G[2]@G[3]; gamma=np.repeat(np.tile(np.diag(g5),V),3).real
coord=np.indices((N,)*4).reshape(4,-1).T; sites=np.arange(V); ds=np.array([N**3,N**2,N,1]); x=coord[:,:3]-N//2; s=(x*x).sum(axis=1); use=s<R*R
q=np.zeros((V,4)); q[:,0]=1; u=R*R-s[use]; c=R*R*s[use]
q[use,:]=np.column_stack((c-u*u,2*R*u[:,None]*x[use]))/(c+u*u)[:,None]
def conj(q):
 z=q.copy();z[:,1:]*=-1;return z
def mul(q,p):
 a,b=q[:,0],q[:,1:]; d,e=p[:,0],p[:,1:]
 return np.column_stack((a*d-(b*e).sum(1),a[:,None]*e+d[:,None]*b+np.cross(b,e)))
def rot(q):
 a,b=q[:,0],q[:,1:]; k=np.zeros((V,3,3)); x,y,z=b.T
 k[:,0,1]=-z;k[:,0,2]=y;k[:,1,0]=z;k[:,1,2]=-x;k[:,2,0]=-y;k[:,2,1]=x
 return (a*a-(b*b).sum(1))[:,None,None]*np.eye(3)+2*b[:,:,None]*b[:,None,:]+2*a[:,None,None]*k
rows=[]; cols=[]; data=[]
for j in range(4):
    nx=sites+ds[j]*(1-N*(coord[:,j]==N-1))
    if j<3:
        p=mul(q,conj(q[nx])); w=p[:,1:] * (coord[:,3]/(N-1)/(1+p[:,0]))[:,None]; nn=(w*w).sum(1)
        ut=np.column_stack((1-nn,2*w))/(1+nn)[:,None]
    else:
        ut=np.zeros_like(q);ut[:,0]=1;ut[coord[:,3]==N-1]=q[coord[:,3]==N-1]
    a=rot(ut)
    if j==3:a[coord[:,3]==N-1]*=-1
    S=g5@(G[j]-np.eye(4))/2
    for l,k in zip(*np.nonzero(S)):
        rr=(sites[:,None]*12+l*3+np.arange(3)).repeat(3,axis=1).ravel()
        cc=np.tile(nx[:,None]*12+k*3+np.arange(3),(1,3)).ravel()
        aa=(S[l,k]*a).ravel()
        mask=abs(aa)>0
        rows.extend((rr[mask],cc[mask]));cols.extend((cc[mask],rr[mask]));data.extend((aa[mask],aa[mask].conjugate()))
ids=np.arange(n)
H=sp.coo_matrix((np.concatenate(data+[4*gamma]),(np.concatenate(rows+[ids]),np.concatenate(cols+[ids]))),shape=(n,n)).tocsr()
print('matrix',H.shape,H.nnz, "Hermitian",np.max(np.abs((H-H.getH()).data),initial=0),flush=True)
if sys.argv[1]=='DW':
  D=H.multiply(gamma[:,None]).tocsr()
  ts=time.time(); l,v=la.eigs(D,k=20,ncv=56,which='SR',tol=2e-8,maxiter=1000)
  print('DW sec',time.time()-ts,flush=True)
  for i in np.argsort(l.real):
    print(l[i],np.vdot(v[:,i],gamma*v[:,i]),np.linalg.norm(D@v[:,i]-l[i]*v[:,i]),flush=True)
else:
  for M in map(float,sys.argv[2:]):
    Hm=H-sp.diags(M*gamma,format='csr')
    ts=time.time()
    a=la.LinearOperator((n,n), matvec=lambda v: Hm@(Hm@v),dtype=np.complex128)
    en,Q=la.eigsh(a,k=12,ncv=30,which='SA',tol=1e-7,maxiter=400)
    w,v=np.linalg.eigh(Q.conj().T@(Hm@Q))
    print('M',M,'e',w,'H^2',en,'res',np.linalg.norm(Hm@(Q@v)-(Q@v)*w,axis=0),'sec',time.time()-ts,flush=True)

```
