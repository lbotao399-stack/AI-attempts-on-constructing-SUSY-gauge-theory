"""Finite-matrix numerical sanity test of local-overlap determinant envelope.

No claim about physical overlap locality, admissibility, Haar transport,
or a continuum source estimate. The matrices obey the stated abstract
normal-circle/accretive and small envelope hypotheses.
"""
import numpy as np
rng=np.random.default_rng(20261230)
worst=-np.inf
worst_accretive=np.inf
for _ in range(2600):
    n=int(rng.integers(2,16))
    X=rng.normal(size=(n,n))+1j*rng.normal(size=(n,n))
    U,_=np.linalg.qr(X)
    ang=rng.uniform(-np.pi,np.pi,n)
    ang[0]=np.pi
    lam=(1+np.exp(1j*ang))/2
    D=(U*lam)@U.conj().T
    m=10**rng.uniform(-6,-.1)
    Dm=m*np.eye(n)+(1-m)*D
    T=np.linalg.solve(Dm,np.eye(n)-D)
    b=np.exp(rng.uniform(-25,-9,n))
    alpha=rng.uniform(.62,.80)
    hb=b**alpha
    e=b/hb
    X=rng.normal(size=(n,n))+1j*rng.normal(size=(n,n))
    J=X/max(1,np.linalg.norm(X,2))
    B=lambda v: np.diag(v)
    perturb=(1-m)*B(np.sqrt(b))@J@B(np.sqrt(b))
    X=np.eye(n)+B(b)@((1-m)*J)
    Jprime=(1-m)**2*J@np.linalg.inv(X)
    assert (1+e.max())*e.max()*np.linalg.norm(Jprime,2)**2 <= 1+1e-12
    G=B(np.sqrt(hb))@T@B(np.sqrt(hb))
    worst_accretive=min(worst_accretive,np.linalg.eigvalsh((G+G.conj().T)/2).min())
    lhs=.5*(np.linalg.slogdet(Dm+perturb)[1]-np.linalg.slogdet(Dm)[1])
    scalar=.5*b.sum()+.25*e.sum()
    rhs=scalar+.5*np.linalg.slogdet(np.eye(n)+G)[1]
    worst=max(worst,lhs-rhs)
assert worst_accretive>-1e-8
assert worst<1e-8
print(f"PASS 2600 normal-circle accretive determinant fixtures; max log(lhs/rhs) {worst:.8g}; minimum accretive margin {worst_accretive:.3g}")
