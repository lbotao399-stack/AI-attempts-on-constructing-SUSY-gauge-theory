import numpy as np, scipy.sparse as sp
from scipy.spatial.transform import Rotation
from scipy.linalg import solve
from scipy.sparse.linalg import eigsh
from itertools import combinations,product
g=np.array([[[0,0,0,-1j],[0,0,-1j,0],[0,1j,0,0],[1j,0,0,0]],[[0,0,0,-1],[0,0,1,0],[0,1,0,0],[-1,0,0,0]],[[0,0,-1j,0],[0,0,0,1j],[1j,0,0,0],[0,-1j,0,0]],[[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]]],dtype=complex)
chir=np.diag([1,1,-1,-1])
pairs=list(combinations(range(4),2))
def comm(x,y):return x@y-y@x
def hs(x):return float(np.sqrt(np.sum(np.abs(x.data)**2)))
def maxabs(x):return float(np.max(np.abs(x.data),initial=0))
def run(N,seed):
 rng=np.random.default_rng(seed); n=N**4; dim=3*n; coords=np.array(list(product(range(N),repeat=4))); ix=np.arange(n)
 idx=lambda p:np.ravel_multi_index(tuple(p.T),(N,)*4)
 neigh=[]; R=Rotation.from_rotvec(rng.normal(scale=.0015,size=(4*n,3))).as_matrix().reshape(4,n,3,3)
 T=[]
 for m in range(4):
  q=coords.copy(); q[:,m]=(q[:,m]+1)%N; j=idx(q); neigh.append(j)
  sign=np.where(coords[:,m]==N-1,-1,1)
  rows=(3*ix[:,None,None]+np.arange(3)[None,:,None]+np.zeros((1,1,3),int)).ravel()
  cols=(3*j[:,None,None]+np.arange(3)[None,None,:]+np.zeros((1,3,1),int)).ravel()
  T.append(sp.coo_matrix(((R[m]*sign[:,None,None]).ravel(),(rows,cols)),shape=(dim,dim)).tocsr())
 I=sp.eye(dim,format='csr'); C=[(t+t.T)*.5 for t in T]; A=[(t-t.T)*.5 for t in T]; B=sum(I-c for c in C)
 K=sum(sp.kron(g[m],A[m],format='csr') for m in range(4))
 H0=sp.kron(np.eye(4),B-I,format='csr')+K; H=sp.kron(chir,I,format='csr')@H0
 L=(B-I)@(B-I)-sum(a@a for a in A); V=sum(sp.kron(g[m],comm(B,A[m]),format='csr') for m in range(4))-sum(sp.kron(g[m]@g[k],comm(A[m],A[k]),format='csr') for m,k in pairs)
 err=H@H-sp.kron(np.eye(4),L,format='csr')-V
 bv=np.array([hs(comm(T[m],T[k]))**2 for m,k in pairs])
 ca=np.array([hs(comm(C[m],A[k]))**2 for m,k in pairs])
 aa=np.array([hs(comm(A[m],A[k]))**2 for m,k in pairs])
 bnorm=sum(hs(comm(B,a))**2 for a in A)
 shift_orth=[]
 for m,k in pairs:
  vals=[comm(T[m] if i==1 else T[m].T,T[k] if j==1 else T[k].T) for i,j in product([-1,1],repeat=2)]
  shift_orth.extend(abs(v.multiply(w.conjugate()).sum()) for v,w in combinations(vals,2))
 plaq=np.array([R[m]@R[k,neigh[m]]@np.swapaxes(R[m,neigh[k]],1,2)@np.swapaxes(R[k],1,2) for m,k in pairs])
 sv=np.linalg.svd(np.eye(3)[None,None]-plaq,compute_uv=False)
 e=sv[:,:,0]
 W=np.sum(1-np.sqrt(np.clip((np.trace(plaq,axis1=-2,axis2=-1)+1)/4,0,1)))
 R0=solve((L+.7*I).toarray(),np.eye(dim),assume_a='pos')
 tr0=0j; tr1=0j
 # Direct blockwise cyclic trace, avoids dense spin-site matrix
 for i,j in product(range(4),repeat=2):
  Hij=H[i*dim:(i+1)*dim,j*dim:(j+1)*dim].tocsr()
  if i==j: tr0+=Hij.multiply(R0.T).sum()
  if Hij.nnz:
   Vji=V[j*dim:(j+1)*dim,i*dim:(i+1)*dim].tocsr()
   if Vji.nnz:
    RH=R0@(Hij@R0);tr1+=Vji.multiply(RH.T).sum()
 print(dict(N=N,seed=seed,nsite=n,H2_hs=hs(err),H2_max=maxabs(err),H_herm=hs(H-H.getH()),AA_rel=np.max(abs(4*aa-bv))/max(bv),CA_rel=np.max(abs(4*ca-bv))/max(bv),BA_rel=abs(bnorm-.5*sum(bv))/sum(bv),V_rel=abs(hs(V)**2-3*sum(bv))/sum(bv),HS_displacement=max(shift_orth),rank2_max=np.max(np.maximum(abs(sv[:,:,1]-e),sv[:,:,2])),plaquette_HS_rel=np.max(abs(bv-2*np.sum(e**2,axis=1)))/max(bv),e_max=e.max(),V2_over_S=hs(V)**2/W,trace_HR0=abs(tr0),trace_linear=abs(tr1)))
for N in [3,4]:
 run(N,1729+N)
