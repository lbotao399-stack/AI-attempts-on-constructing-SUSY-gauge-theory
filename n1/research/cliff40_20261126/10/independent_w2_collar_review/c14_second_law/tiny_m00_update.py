import numpy as np, itertools, hashlib, importlib.util, sys, json
from pathlib import Path
import sympy as sy
p=sys.argv[1]
assert hashlib.sha256(Path(p).read_bytes()).hexdigest()=='fabb8375936d438db9a049852797ba37261e5b5bb55451ccdc4399c04bb8dc9e'
spec=importlib.util.spec_from_file_location('wilson_gauge',p); m=importlib.util.module_from_spec(spec); spec.loader.exec_module(m)
N=2; sites=N**3; ns=3*sites; q=2*ns; k=2592/20735
coords=list(itertools.product(range(N),repeat=3)); src=np.array(coords)
dst=np.array([[coords.index(tuple((np.array(x)+e)%N)) for e in np.eye(3,dtype=int)] for x in coords])
base=np.zeros((sites,3,4)); base[:,:,0]=1
moves=((0,0,1),(0,1,2)) # fixed exterior link replacements, not gauge transformation
P=np.array(([[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]])); eps=np.array([[0,1],[-1,0]])
def op(u):
    R=m.adjoint(u); B=np.eye(ns); A=np.zeros((q,q),complex)
    for i in range(3):
        T=np.zeros_like(B)
        for x,y in enumerate(dst[:,i]): T[3*x:3*x+3,3*y:3*y+3]=R[x,i]
        B-=k*(T+T.T); A+=1j*k*np.kron(eps@P[i],T-T.T)
    B=np.kron(np.eye(2),B)
    Q=np.block([[A,-B.T],[B,A.conj().T]])
    w=[m.mul(m.mul(m.mul(u[:,i],u[dst[:,i],j]),m.inv(u[dst[:,j],i])),m.inv(u[:,j]))[:,0] for i,j in [(0,1),(0,2),(1,2)]]
    return Q,np.array(w)
idx=sorted({s*q+t*ns+3*x+c for a,i,_ in moves for x in [a,dst[a,i]] for s in range(2) for t in range(2) for c in range(3)})
np_=np.ix_(idx,idx)
Q0,w0=op(base); basis=np.eye(2*q)[:,idx]
X=np.linalg.solve(Q0,basis); G=X[idx,:]
res=np.linalg.norm(np.einsum("ik,kj->ij",Q0,X)-basis,ord='fro')
records=[]
for u,v in itertools.product(range(2),repeat=2):
    U=base.copy()
    for use,(a,i,h) in zip((u,v),moves):
        if use: U[a,i]=np.eye(4)[h]
    Q,w=op(U); E=Q-Q0
    allowed=np.zeros(E.shape,bool);allowed[np_]=True
    assert not np.count_nonzero(E[~allowed])
    K=np.eye(len(idx))+np.einsum("ik,kj->ij",G,E[np_])
    lB=np.log(abs(np.diag(np.linalg.qr(Q0,mode="r")))).sum()/2; lGauss=np.log(abs(np.diag(np.linalg.qr(K,mode="r")))).sum()/2
    direct=np.log(abs(np.diag(np.linalg.qr(Q,mode="r")))).sum()/2
    assert abs(lB+lGauss-direct)<2e-13
    if u or v: assert np.count_nonzero(w!=w0)>0
    logv=8*(w.sum()-3*sites)
    records.append(dict(bits=[u,v],rank=sy.Matrix([[int(round(complex(v/k).real))+sy.I*int(round(complex(v/k).imag)) for v in row] for row in E[np_]]).rank(),plaquette_diff=int(np.count_nonzero(w!=w0)),log_v=float(logv),log_gaussian_rel=float(lGauss),log_m00_shifted=float(logv+lB+lGauss)))
print(json.dumps(dict(support=len(idx),residual_float=res,records=records),indent=2))
