"""Finite algebra sanity test of normalized probability-unitary row Gram expansion.
No assumption about the actual interacting selected row or its renewal.
"""
import numpy as np
rng=np.random.default_rng(20261230)
min_loss=np.inf; min_upper=np.inf; cancel=0.
for _ in range(2400):
    d=int(rng.integers(2,8)); n=int(rng.integers(2,12)); q=int(rng.integers(1,7))
    w=rng.dirichlet(np.ones(n))
    # Each real noise direction produces one skew generator per path.
    X=rng.normal(size=(q,n,d,d)); A=(X-X.transpose(0,1,3,2))/2
    # Generic correlations already represented by PSD covariance square root.
    R=rng.normal(size=(q,q)); covroot=R/max(np.linalg.norm(R,2),1.)
    A=np.einsum('kl,lmij->kmij',covroot,A)
    K=np.einsum('m,kmij->kij',w,A)
    H=.5*np.einsum('m,kmij,kmjl->il',w,A,A)
    KtK=np.einsum('kji,kjl->il',K,K)
    loss=-(H+H.T+KtK)
    upper=-(H+H.T)
    min_loss=min(min_loss,np.linalg.eigvalsh(loss).min())
    min_upper=min(min_upper,np.linalg.eigvalsh(upper-loss).min())
    # Tracial scalar U for this finite example. A separate scalar b can be arbitrary.
    U=np.trace(H).real/d; b=U+rng.normal()
    combined_lower=2*(U-b)
    cancel=max(cancel,abs(combined_lower+2*(b-U)))
assert min_loss>-1e-9 and min_upper>-1e-9 and cancel<1e-9
print(f"PASS 2400 normalized positive-weight path-row Gram fixtures; min loss PSD {min_loss:.3g}; min upper margin {min_upper:.3g}; scalar cancellation error {cancel:.3g}")
