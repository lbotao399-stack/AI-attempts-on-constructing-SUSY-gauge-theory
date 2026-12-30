"""Finite-dimensional numerical check of asymmetric chiral determinant envelope.
No physical gauge locality, measure transport, Pfaffian orientation, or continuum claim.
"""
import numpy as np
rng=np.random.default_rng(20261231)
worst=-np.inf
worst_accretive=np.inf
worst_identity=0.
for _ in range(2200):
    k=int(rng.integers(2,9)); n=2*k
    U=[]
    for _j in (0,1):
        X=rng.normal(size=(k,k))+1j*rng.normal(size=(k,k))
        U.append(np.linalg.qr(X)[0])
    Q=np.zeros((n,n),complex);Q[:k,:k]=U[0];Q[k:,k:]=U[1]
    theta=rng.uniform(.01,np.pi,k)
    theta[0]=np.pi
    theta[1]=0.
    v=np.diag(np.concatenate([np.cos(theta)]*2)).astype(complex)
    v[:k,k:]=1j*np.diag(np.sin(theta));v[k:,:k]=1j*np.diag(np.sin(theta))
    D=(np.eye(n)+Q@v@Q.conj().T)/2
    mp=10**rng.uniform(-5,-.5); mm=10**rng.uniform(-7,-.8)
    a=np.concatenate([np.full(k,mp),np.full(k,mm)])
    S=np.diag(np.sqrt(1-a))
    Id=np.eye(n)
    DA=Id-S@(Id-D)@S
    M=D+np.diag(a)@(Id-D)
    K=(Id-D)@np.linalg.solve(M,Id)
    worst_identity=max(worst_identity,np.linalg.norm(np.linalg.solve(DA,Id)-(Id+S@K@S),2)*min(mp,mm))
    b=np.exp(rng.uniform(-25,-9,n)); alpha=rng.uniform(.62,.80); hb=b**alpha
    E=b/hb
    X=rng.normal(size=(n,n))+1j*rng.normal(size=(n,n))
    J=X/max(1,np.linalg.norm(X,2))
    B=lambda v: np.diag(v)
    perturb=S@B(np.sqrt(b))@J@B(np.sqrt(b))@S
    G=B(np.sqrt(hb))@S@K@S@B(np.sqrt(hb))
    worst_accretive=min(worst_accretive,np.linalg.eigvalsh((G+G.conj().T)/2).min())
    anew=a+(1-a)*hb
    Snew=np.diag(np.sqrt(1-anew))
    Dnew=Id-Snew@(Id-D)@Snew
    lhs=.5*np.linalg.slogdet(DA+perturb)[1]
    rhs=.5*np.linalg.slogdet(Dnew)[1]+.5*b.sum()+.25*E.sum()
    worst=max(worst,lhs-rhs)
assert worst_identity<1e-8
assert worst_accretive>-1e-8
assert worst<1e-8
print(f"PASS 2200 asymmetric chiral overlap fixtures; max log(lhs/rhs) {worst:.8g}; min accretive margin {worst_accretive:.3g}; max scaled inverse identity error {worst_identity:.3g}")
