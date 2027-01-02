"""Octet short-distance normalization and physical reflection signs, pi^2 suppressed on each line."""
import numpy as np
from itertools import combinations
from finite import eye, gamma, spin_j, chir, close, col, rng
planes=list(combinations(range(4),2))
C=-spin_j@chir
def wedge(a):
    return np.array([[a[i,k]*a[j,l]-a[i,l]*a[j,k] for k,l in planes] for i,j in planes])
def slash(v):
    return sum(a*g for a,g in zip(v,gamma))
def tensors(v):
    r2=np.dot(v,v)
    x=-slash(v)@(-C)/r2**2
    f=6*wedge(eye(4)-2*np.outer(v,v)/r2)/r2**2
    return x,f
def cov(v):
    x,f=tensors(v)
    return -8*wedge(x),8*np.kron(f,x)
for mu in range(4):
    s=C@gamma[mu]
    n=eye(4)[mu]
    bil,current=cov(-n)
    close(-wedge(s)@bil,8*eye(6))
    close(np.kron(wedge(eye(4)-2*np.outer(n,n)),s)@current,48*eye(24))
for _ in range(10):
    v=rng.normal(size=4)
    v/=np.linalg.norm(v)
    bil,current=cov(v)
    close(bil@bil.conj().T,64*eye(6))
    close(current@current.conj().T,48**2*eye(24))
    # Differentiate the free FX covariance using centered difference of complex matrices
    e=1e-5
    for channel in (0,1):
        tot=0
        for mu in range(4):
            B=np.hstack([gamma[i]@gamma[j]@gamma[mu] if channel==0 else
                         (i==mu)*gamma[j]-(j==mu)*gamma[i] for i,j in planes])
            h=e*eye(4)[mu]
            tot=tot+B@(cov(v+h)[1]-cov(v-h)[1])/(2*e)
        sig=np.linalg.svd(tot,compute_uv=False)
        if channel==0:
            assert sig[0]<1e-4, sig
        else:
            assert sig[-1]>1, sig
close(np.einsum("aij,bji->ab",col,col)/3,eye(8)/6)
print("SU(3) unit metric, reflected 6 and 24 Gram blocks, divergence ranks 0 and 4 passed")
