"""Finite IMS soft penalty test on periodic one-dimensional band matrices."""
import numpy as np
rng=np.random.default_rng(20261230)
ct=0;err=0.
for n in (20,24,28,32,36):
 for _ in range(60):
    D=np.zeros((n,n),complex)
    for i in range(n):
        D[i,i]=rng.normal()+1j*rng.normal()
        D[i,(i+1)%n]=rng.normal()+1j*rng.normal()
    D/=max(1,np.linalg.norm(D,2))
    A=D.conj().T@D
    R=int(rng.integers(3,8))
    sites=np.arange(n);dist=np.minimum((sites[:,None]-sites[None,:])%n,(sites[None,:]-sites[:,None])%n)
    chi=np.maximum(0,1-dist/R);chi/=np.sqrt(np.sum(chi*chi,axis=0))
    ims=sum((D*c).conj().T@(D*c) for c in chi)
    C=max(0,np.linalg.eigvalsh(ims-2*A).max())*R**2
    kap=C+1;lam=kap/R**2
    pen=np.zeros((n,n),complex);m=0
    for c in chi:
        ids=np.flatnonzero(c)
        s,U=np.linalg.eigh(A[np.ix_(ids,ids)])
        Q=U[:,s<lam]
        M=np.zeros((n,Q.shape[1]),complex);M[ids,:]=c[ids,None]*Q
        pen+=lam*(M@M.conj().T);m+=Q.shape[1]
    diff=2*A+(C/R**2)*np.eye(n)+pen-lam*np.eye(n)
    assert np.linalg.eigvalsh(diff).min()>=-1e-9
    assert np.linalg.eigvalsh(pen).max()<=lam+1e-9
    v=.005;Av=(1-v)*A+v*np.eye(n);B=np.eye(n)-A
    assert np.linalg.eigvalsh(Av+pen).min()>=1/(4*R*R)-1e-9
    s0=v*np.trace(B@(np.linalg.inv(Av)-np.linalg.inv(Av+pen))).real/4
    assert -1e-9<=s0<=m/4+1e-9
    ct+=1
print(f"PASS {ct} finite local IMS adaptive soft-penalty tests (1D algebra; not physical gauge law)")
