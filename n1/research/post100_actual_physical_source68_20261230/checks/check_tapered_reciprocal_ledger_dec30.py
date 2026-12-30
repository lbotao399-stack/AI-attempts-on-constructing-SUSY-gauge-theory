"""Numerical sanity check for the finite weighted Gaussian reciprocal ledger.
Not an exact proof, physical source construction, or continuum verification.
"""
import numpy as np
rng = np.random.default_rng(20261230)
worst_scalar, worst_mean, worst_det, worst_inv = [np.inf]*4
max_recip = 0.
for _ in range(2400):
    n=int(rng.integers(3,17)); m=int(rng.integers(1,n)); k=n-m
    q,_=np.linalg.qr(rng.normal(size=(n,n)))
    T,A=q[:,:m],q[:,m:]
    w=np.exp(-rng.uniform(0,8,n)); w[rng.random(n)<.3]=1.
    sigma=np.exp(rng.uniform(-11,5,n)); sigma[rng.random(n)<.4]=0.
    wp=1/(1/w+sigma)
    H=T.T@(w[:,None]*T)
    Hp=T.T@(wp[:,None]*T)
    E=1-wp
    C=T.T@(E[:,None]*A)
    M=C.T@np.linalg.solve(Hp,C)
    scalar=A.T@(E[:,None]*A)+M
    cap=A.T@((1/wp-1)[:,None]*A)
    invcap=T.T@((1/wp-1)[:,None]*T)
    invdef=np.linalg.solve(Hp,np.eye(m))-np.eye(m)
    worst_scalar=min(worst_scalar,np.linalg.eigvalsh(cap-scalar).min())
    worst_mean=min(worst_mean,np.linalg.eigvalsh(cap-M).min())
    worst_inv=min(worst_inv,np.linalg.eigvalsh(invcap-invdef).min())
    d=np.linalg.slogdet(Hp)[1]-np.linalg.slogdet(H)[1]-np.log(wp/w).sum()
    worst_det=min(worst_det,d)
    max_recip=max(max_recip,np.max(np.abs((1/wp-1)-(1/w-1)-sigma)))
assert min(worst_scalar,worst_mean,worst_inv,worst_det)>-1e-7
assert max_recip<1e-9
print(f"PASS 2400 finite real Gaussian fixtures; min scalar {worst_scalar:.3g}, mean {worst_mean:.3g}, inverse {worst_inv:.3g}, determinant {worst_det:.3g}; max reciprocal error {max_recip:.3g}")
