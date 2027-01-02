"""Finite diagnostic of exact own-window identities and weighted tail prices.
Not an assertion about the original physical source or a native replay.
"""
import numpy as np
rng=np.random.default_rng(4331)
for trial in range(80):
    n=int(rng.integers(12,37))
    d=np.array([[min((i-j)%n,(j-i)%n) for j in range(n)] for i in range(n)])
    L=np.where(d<=1,rng.uniform(-.12,.12,(n,n)),0.)
    A=L.T@L+np.eye(n)
    rad=int(rng.integers(2,n//2))
    R=np.zeros_like(A)
    for i in range(n):
        I=np.where(d[:,i]<=rad)[0]
        R[I,i]=np.linalg.solve(A[np.ix_(I,I)],np.eye(n)[I,i])
    inv=np.linalg.inv(A)
    ER=A@R-np.eye(n)
    C=(R+R.T)/2
    E=A@C-np.eye(n)
    j=rng.normal(size=n)
    w=-A@R.T@j+j
    assert np.max(abs(ER[d<=rad]))<1.e-12
    assert np.allclose(E,(ER+A@ER.T@inv)/2,atol=1e-12)
    assert np.allclose(w,-A@ER.T@inv@j,atol=1e-12)
    assert np.allclose(C-inv,(inv@ER+ER.T@inv)/2,atol=1e-12)
    a0=.8
    K=max(np.max(np.sum(abs(A)*np.exp(a0*d),0)),np.max(np.sum(abs(A)*np.exp(a0*d),1)))
    lam=1.
    eta=min(a0/2,lam*a0/(8*K))
    assert np.max(abs(R)*np.exp(eta*d))<=2/lam+1e-12
    assert np.max(abs(inv)*np.exp(eta*d))<=2/lam+1e-12
    ERprice=(2*K/lam)*np.exp(-eta*rad/2)*np.exp(-eta*d/2)
    assert np.max(abs(ER)-ERprice)<1e-12
    # weighted inverse difference => same full C positive for this finite source.
    assert np.linalg.eigvalsh(C)[0]>0
    Ecap=max(np.max(np.sum(abs(E)*np.exp(eta*d/4),0)),np.max(np.sum(abs(E)*np.exp(eta*d/4),1)))
    pc=np.sqrt(Ecap)*np.max(np.sum(np.exp(-eta*d/8),1))
    assert np.max(np.sum(np.sqrt(abs(E)),1))<=pc+1e-12
    assert np.max(np.sum(np.sqrt(abs(E)),0))<=pc+1e-12
print('PASS 80 finite periodic Gram/own-window identities and weighted sqrt row/column bounds; diagnostic only')
