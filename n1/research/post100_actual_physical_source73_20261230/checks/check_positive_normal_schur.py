"""Finite exact-identity sanity checks for positive normal Schur mass score."""
import numpy as np
rng=np.random.default_rng(20261230)
count=0
largest=0.
for n in range(8,24,2):
    for z in range(120):
        U=np.linalg.qr(rng.normal(size=(n,n))+1j*rng.normal(size=(n,n)))[0]
        eig=rng.uniform(0,1,n)
        eig[:z%5]=0. # exact nulls in the starting spectrum
        A=(U*eig)@U.conj().T
        v=np.exp(rng.uniform(-10,-.3))
        S=(1-v)*A+v*np.eye(n)
        B=np.eye(n)-A
        total=v*np.trace(np.linalg.solve(S,B)).real/4
        pieces=0.
        for k in (n//3,n//3,n//5):
            H=S[:k,:k];C=S[:k,k:]
            E=np.vstack([-np.linalg.solve(H,C),np.eye(S.shape[0]-k)])
            pieces+=v*np.trace(np.linalg.solve(H,B[:k,:k])).real/4
            S1=E.conj().T@S@E
            B1=E.conj().T@B@E
            for X in (v*B1,S1-v*B1):
                assert np.linalg.eigvalsh((X+X.conj().T)/2).min()>=-1e-9*max(1,np.linalg.norm(S1,2))
            S,B=S1,B1
        low=v*np.trace(np.linalg.solve(S,B)).real/4
        assert -1e-9<=low<=S.shape[0]/4+1e-9
        err=abs(total-pieces-low)/max(1,abs(total));largest=max(largest,err)
        assert err<1e-8
        count+=1
print(f"PASS {count} finite nested normal Schur checks; largest scaled score telescoping error {largest:.3g}")
