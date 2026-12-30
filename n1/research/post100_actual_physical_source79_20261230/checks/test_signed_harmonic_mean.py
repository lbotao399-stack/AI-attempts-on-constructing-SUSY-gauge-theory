"""Finite numerical sanity checks for exact signed mean defect/conditional Gaussian receiver."""
import numpy as np
rng=np.random.default_rng(79080)
for i in range(1000):
    n=8; k=3
    U,_=np.linalg.qr(rng.normal(size=(n,n)))
    PT=U[:,:k]@U[:,:k].T
    S=np.eye(n)-PT
    a=U[:,k:]@rng.normal(size=n-k)
    V,_=np.linalg.qr(rng.normal(size=(n-k,n-k)))
    E=U[:,k:]@V@np.diag(rng.uniform(0,1,n-k))@V.T@U[:,k:].T
    J=rng.normal(size=(n,n));J=(J+J.T)/2
    J/=max(1,np.linalg.norm(J,2))
    m=(np.eye(n)-E)@a
    Ia=a@E@a;Ij=(J@a)@E@(J@a)
    lhs=abs(m@J@m-a@J@a)
    rhs=2*np.sqrt(Ia*Ij)+np.linalg.norm(J,2)*Ia
    assert lhs<=rhs+1e-9
    # True signed Gaussian receiver; use safe strict gap.
    C=PT+E
    dc,W=np.linalg.eigh(C);B=W@np.diag(np.sqrt(np.maximum(dc,0)))@W.T
    K=B@J@B
    lam=.2
    R=np.eye(n)-2*lam*K
    assert np.linalg.eigvalsh(R).min()>.59
    corr=2*lam**2*(J@m)@B@np.linalg.solve(R,B@(J@m))
    cap=2*lam**2*(J@m)@C@(J@m)/np.linalg.eigvalsh(R).min()
    assert corr<=cap+1e-9
print("PASS 1,000 finite real signed harmonic mean-defect and Gaussian completion sanity checks.")
print("No physical normalization, protected fluctuation block or actual thermal margin is tested.")
