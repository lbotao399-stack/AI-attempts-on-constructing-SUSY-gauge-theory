"""Numeric verification of the weighted range-projection derivative only."""
import numpy as np
rng=np.random.default_rng(20261230)
ratio=0.; err=0.
for _ in range(1600):
    n=int(rng.integers(4,20)); k=int(rng.integers(1,n))
    T,_=np.linalg.qr(rng.normal(size=(n,k)))
    w=np.exp(rng.uniform(-15,0,n)); eta=w.min(); W=np.sqrt(w)[:,None]
    DT=rng.normal(size=(n,k)); DT-=T@(T.T@DT+DT.T@T)/2
    DT/=max(np.linalg.norm(DT,2),1e-20)
    Z=W*T; dZ=W*DT
    U,s,Vh=np.linalg.svd(Z,full_matrices=False); P=U@U.T
    Zp=(Vh.T/s)@U.T
    K=(np.eye(n)-P)@dZ@Zp
    dP=K+K.T
    ratio=max(ratio,np.linalg.norm(dP,2)*np.sqrt(eta)/(2*np.linalg.norm(DT,2)))
    eps=1e-4*min(1,s.min())
    Up=np.linalg.qr(Z+eps*dZ)[0]
    Um=np.linalg.qr(Z-eps*dZ)[0]
    fd=(Up@Up.T-Um@Um.T)/(2*eps)
    err=max(err,np.linalg.norm(fd-dP,2)/max(1,np.linalg.norm(dP,2)))
assert ratio<=1+1e-9 and err<2e-6
print(f"PASS 1600 weighted range projector derivative fixtures; max bound ratio {ratio:.5g}, relative finite-difference error {err:.3g}")
