import json
import numpy as np
from scipy.linalg import lu_factor
N=6
sites=list(np.ndindex(N,N,N))
index={x:i for i,x in enumerate(sites)}
d=6*len(sites)
eps=np.array([[0,1],[-1,0]],complex)
sigma=np.array([[[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]]],complex)
u=(0,0,0)
v=(1,0,0)
R1=np.array([[-7/25,-24/25,0],[24/25,-7/25,0],[0,0,1]])
def native(nonzero):
    B=np.eye(d,dtype=np.complex128)
    P=np.zeros((d,d),dtype=np.complex128)
    for x in sites:
        a=slice(6*index[x],6*(index[x]+1))
        for k in range(3):
            y=tuple((x[i]+(k==i))%N for i in range(3))
            b=slice(6*index[y],6*(index[y]+1))
            R=R1 if nonzero and x==u and k==0 else np.eye(3)
            C=np.kron(np.eye(2),R)
            D=np.kron(eps@sigma[k],R)
            B[a,b]-=C/8;B[b,a]-=C.T/8
            P[a,b]+=0.5j*D;P[b,a]-=0.5j*D.T
    assert np.array_equal(B,B.conj().T) and np.array_equal(P,-P.T)
    return np.block([[B,P.conj().T/4],[-P/4,B.T]])
K=native(False)
L=native(True)
idx=np.array([c+6*index[x]+q*d for q in range(2) for x in (u,v) for c in range(6)])
Delta=L-K
delta=Delta[np.ix_(idx,idx)]
assert len(idx)==24 and np.count_nonzero(Delta)==np.count_nonzero(delta)
G=np.linalg.solve(K,np.eye(2*d)[:,idx])[idx,:]
def slog(A):
    # Accumulate logs from individual pivot magnitudes, never form det(A).
    LU, piv=lu_factor(A,check_finite=True)
    diag=np.diag(LU)
    mag=np.abs(diag)
    assert np.all(mag>1e-12)
    phase=np.prod(diag/mag)*(-1)**np.count_nonzero(piv!=np.arange(len(piv)))
    return phase, np.log(mag).sum()
s0,t0=slog(K)
s1,t1=slog(L)
s2,t2=slog(np.eye(24)+np.einsum("ij,jk->ik",G,delta,optimize=False))
assert max(abs(s-1) for s in (s0,s1,s2))<1e-9
assert abs(t1-t0-t2)<1e-9
print(json.dumps({"N":N,"native_mode_count":d,"doubled_support":len(idx),
    "local_delta_rank":int(np.count_nonzero(np.linalg.svd(delta,compute_uv=False)>1e-12)),"log_F00_ratio":float(t2/2),
    "logdet_abs_error":float(abs(t1-t0-t2)),"actual_thermal_receiver":False},sort_keys=True))
