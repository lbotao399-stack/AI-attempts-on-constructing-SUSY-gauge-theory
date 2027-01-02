"""Deterministic finite checks of actual operator and weighted inverse algebra.
Not a native selected physical stage or continuum result.
"""
import numpy as np
rng=np.random.default_rng(20270102)
for _ in range(500):
    n=5;m=9
    L0=rng.normal(size=(m,n)); L1=rng.normal(size=(m,n)); L2=rng.normal(size=(m,n))
    t=rng.uniform(-.03,.03)
    L=L0+t*L1+t*t*L2/2
    def schur(x):
        return np.sqrt(np.max(np.sum(np.abs(x),axis=0))*np.max(np.sum(np.abs(x),axis=1)))
    B0=max(schur(L0),schur(L)); B0=max(B0,schur(L0)+abs(t)*schur(L1)+t*t*schur(L2)/2)
    B1=schur(L1)+abs(t)*schur(L2);B2=schur(L2)
    A=L.T@L+np.eye(n);A0=L0.T@L0+np.eye(n)
    E=A-A0; E1=t*(L0.T@L1+L1.T@L0)
    assert np.linalg.norm(E,2)<=2*B0*B1*abs(t)+1e-10
    assert np.linalg.norm(E-E1,2)<=(B1*B1+B0*B2)*t*t+1e-10
    m0=np.min(np.linalg.eigvalsh(A)); dist=np.abs(np.arange(n)[:,None]-np.arange(n)[None,:])
    K=max(np.max(np.sum(np.abs(A)*dist*np.exp(dist),axis=0)),np.max(np.sum(np.abs(A)*dist*np.exp(dist),axis=1)))
    theta=min(.5,m0/(2*K)) if K>0 else .5
    for c in range(n):
        d=np.exp(theta*dist[c]); Aconj=d[:,None]*A/d[None,:]
        assert np.linalg.norm(Aconj-A,2)<=m0/2+1e-10
        assert np.linalg.norm(np.linalg.inv(Aconj),2)<=2/m0+1e-10
        R=np.linalg.inv(A)
        assert np.all(np.abs(R[:,c])<=2/m0*np.exp(-theta*dist[c])+1e-10)
    # derivative of one actual own-window mean, independent of fixed z
    j0=rng.normal(size=n); j1=rng.normal(size=n)
    D=L1.T@L0+L0.T@L1
    R0=np.linalg.inv(A0)
    mup=R0@D@R0@j0-R0@j1
    h=1e-6
    Lp=L0+h*L1+h*h*L2/2
    Lm=L0-h*L1+h*h*L2/2
    mu=lambda M,j:-np.linalg.solve(M.T@M+np.eye(n),j)
    fd=(mu(Lp,j0+h*j1)-mu(Lm,j0-h*j1))/(2*h)
    assert np.allclose(fd,mup,atol=1e-7,rtol=1e-6)
print('PASS 500 Schur quadratic, actual window conjugated inverse and own-window mean derivative cases')
