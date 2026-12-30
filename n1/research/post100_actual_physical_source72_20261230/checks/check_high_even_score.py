"""Finite GW high-compression identity; not interacting probability."""
import numpy as np
rng=np.random.default_rng(20261230)
count=0
largest=0.
for n in range(4,20,2):
    Gamma=np.diag([1]*(n//2)+[-1]*(n//2))
    for _ in range(150):
        Q=np.linalg.qr(rng.normal(size=(n,n))+1j*rng.normal(size=(n,n)))[0]
        eps=Q@Gamma@Q.conj().T
        D=(np.eye(n)+Gamma@eps)/2
        k=int(rng.integers(1,n))
        # Arbitrary high orthonormal compression, no physical gap asserted.
        H=np.linalg.qr(rng.normal(size=(n,k))+1j*rng.normal(size=(n,k)))[0]
        J=np.eye(n)-H@H.conj().T
        Dh=H.conj().T@D@H
        Kh=np.linalg.inv(Dh)-np.eye(k)
        Dl=J@D@H
        rhs=np.linalg.solve(Dh.conj().T,Dl.conj().T@Dl@np.linalg.inv(Dh))
        err=np.linalg.norm((Kh+Kh.conj().T)/2-rhs)/max(1,np.linalg.norm(rhs))
        largest=max(largest,err);assert err<2e-8
        m=.04/max(1,np.linalg.norm(Kh,2))
        z=np.eye(k)-m*m*(Kh@Kh)
        _,l0=np.linalg.slogdet(z)
        _,lp=np.linalg.slogdet(np.eye(k)+m*Kh)
        _,lm=np.linalg.slogdet(np.eye(k)-m*Kh)
        err=abs(l0-lp-lm);largest=max(largest,err);assert err<2e-8
        # Central squared-mass logarithmic derivative of even geometric mean
        # of the absolute Majorana ratio.
        v=m*m
        exact=(-v/4*np.trace(np.linalg.solve(z,Kh@Kh))).real
        def f(t):
            return np.linalg.slogdet(np.eye(k)-t*(Kh@Kh))[1]/4
        diff=(f(v*(1+1e-4))-f(v*(1-1e-4)))/(2e-4)
        err=abs(exact-diff);largest=max(largest,err);assert err<2e-8
        count+=1
print(f"PASS {count} finite compressed GW high-even tests; largest scaled error {largest:.3g}")
