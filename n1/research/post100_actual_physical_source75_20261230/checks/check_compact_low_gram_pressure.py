"""Finite same-field normal-overlap mass enhancement inequality for local spectral Gram."""
import numpy as np
rng=np.random.default_rng(20261230)
ct=0;err=0.
for n in range(8,31,2):
 for j in range(100):
    m=float(np.exp(rng.uniform(-11,-2)))
    phase=rng.uniform(-np.pi,np.pi,n)
    phase[:j%5]=np.pi
    if n>6:phase[5:7]=np.pi-m*rng.uniform(0,2,2)
    d=(1+np.exp(1j*phase))/2
    A=np.abs(d)**2
    K=(1-d)/(m+(1-m)*d)
    Q=np.linalg.qr(rng.normal(size=(n,n))+1j*rng.normal(size=(n,n)))[0]
    low=A<=m*m
    E=Q[:,low]
    local=np.sort(rng.choice(n,int(rng.integers(1,n+1)),replace=False))
    b=np.exp(rng.uniform(-5,0))
    H=np.zeros(n);H[local]=b
    G=(1-m)*np.sqrt(H)[:,None]*((Q*K)@Q.conj().T)*np.sqrt(H)[None,:]
    Re=(G+G.conj().T)/2
    lhs=np.linalg.slogdet(np.eye(n)+G)[1]/2
    rhs0=np.linalg.slogdet(np.eye(n)+Re)[1]/2
    assert lhs>=rhs0-1e-9
    if E.shape[1]:
       # actual minimum low Re K, not a fitted numerical constant
       c=float(np.min(K[low].real)*m)
       rhs=np.linalg.slogdet(np.eye(E.shape[1])+(1-m)*c*b/m*(E[local].conj().T@E[local]))[1]/2
       assert rhs0>=rhs-1e-9
       err=max(err,max(0,rhs-lhs))
    ct+=1
print(f"PASS {ct} finite compact local low-Gram pressure inequalities; max discrepancy {err:.3g}")
