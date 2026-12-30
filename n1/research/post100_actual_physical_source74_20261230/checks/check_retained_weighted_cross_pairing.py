"""Finite checks for downgraded retained-row variance and cross-mean pairing."""
import numpy as np
rng=np.random.default_rng(20261230)
count=0;err=0
for n in range(4,16):
 for _ in range(100):
    O=np.linalg.qr(rng.normal(size=(n,n)))[0]
    k=int(rng.integers(1,n));T=O[:,:k];A=O[:,k:]
    W=np.exp(-rng.uniform(0,6,n));tau=np.exp(rng.uniform(-4,4,n))
    S=tau/(W+tau);Wp=W*S
    H=T.T@(Wp[:,None]*T)
    WT=np.sqrt(Wp)[:,None]*T
    P=WT@np.linalg.solve(H,WT.T)
    R=np.sqrt(Wp)[:,None]*(np.eye(n)-P)*np.sqrt(Wp)[None,:]
    E=np.eye(n)-R
    Qs=np.diag(1-S)+np.sqrt(S)[:,None]*P*np.sqrt(S)[None,:]
    Qa=np.sqrt(W)[:,None]*Qs*np.sqrt(W)[None,:]+np.diag(1-W)
    M=R@A
    e=np.linalg.norm(Qa-E);err=max(err,e);assert e<1e-8
    assert np.linalg.eigvalsh((np.eye(n)-E-M@M.T+(np.eye(n)-E-M@M.T).T)/2).min()>=-1e-9
    y=rng.normal(size=n-k);h=rng.normal(size=n);a=A@y
    I=np.sum((1/Wp-1)*a*a)
    assert a@E@a<=I+1e-8*max(1,I)
    assert abs(h@(M-A)@y)<=np.sqrt(max(0,(h@E@h)*I))+1e-8*max(1,np.sqrt(I))
    count+=1
print(f"PASS {count} weighted retained-row Gaussian covariance identities; max matrix residual {err:.3g}")
