"""Finite check of the retained-subset Schur identity and inverse excess.
This checks linear algebra only, not the physical locality or metric estimate.
"""
import numpy as np
rng=np.random.default_rng(20261230)
count=0
largest=0.0
for m in range(3,14):
    for _ in range(100):
        k=int(rng.integers(1,m+1))
        T=np.linalg.qr(rng.normal(size=(m,k)))[0]
        # Positive attenuation and orthogonal ordinary coarse direction.
        w=np.exp(-rng.uniform(0,12,m))
        a=rng.normal(size=m); a-=T@(T.T@a)
        H=T.T@(w[:,None]*T)
        h=np.linalg.solve(H,np.eye(k))
        x=-h@(T.T@(w*a))
        J=np.sort(rng.choice(k,int(rng.integers(1,k+1)),replace=False))
        Jc=np.setdiff1d(np.arange(k),J)
        G=h[np.ix_(J,J)]
        Delta=T[:,J].T@((1/w-1)[:,None]*T[:,J])
        Gi=np.linalg.solve(G,np.eye(len(J)))
        def psd(A, scale):
            # Scale against operands, not the nearly cancelling difference.
            return np.linalg.eigvalsh((A+A.T)/2).min()>=-1e-8*max(1,scale)
        assert psd(np.eye(len(J))+Delta-G,np.linalg.norm(G,2)+np.linalg.norm(Delta,2))
        assert psd(Gi-np.eye(len(J))+Delta,np.linalg.norm(Gi,2)+np.linalg.norm(Delta,2))
        u=rng.normal(size=len(J))
        y=np.zeros(k);y[J]=u-x[J]
        if len(Jc):
            y[Jc]=-np.linalg.solve(H[np.ix_(Jc,Jc)],H[np.ix_(Jc,J)]@y[J])
        z=(u-x[J])@Gi@(u-x[J])
        err=abs(y@H@y-z)/max(1,abs(z))
        largest=max(largest,err)
        assert err<1e-8
        assert x[J]@Gi@x[J] <= x@H@x+1e-8*max(1,x@H@x)
        count+=1
print(f"PASS {count} finite retained Schur/excess trials; maximum scaled equality error {largest:.3g}")
