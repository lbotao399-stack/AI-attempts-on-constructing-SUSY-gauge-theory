"""Numerical sanity checks for arbitrary bounded-amplitude determinant envelope.
Tests matrix inequalities, not original Wilson gauge locality, Haar maps,
positivity of local mass coefficients, or continuum claims.
"""
import numpy as np
rng=np.random.default_rng(20261231)
worst=-np.inf
worst_psd=np.inf
worst_factor=-np.inf
for _ in range(2600):
    n=int(rng.integers(3,16))
    z=rng.normal(size=(n,n))+1j*rng.normal(size=(n,n))
    G=z.conj().T@z / n + 1j*(z+z.conj().T)*10**rng.uniform(-1,4)
    z=rng.normal(size=(n,n))+1j*rng.normal(size=(n,n))
    J=z/max(1,np.linalg.norm(z,2))
    b=np.exp(rng.uniform(-22,3,n)); alpha=rng.uniform(.5,.85)
    h=np.minimum(.25,b**alpha); e=b/h
    B=np.diag(b); E=np.diag(e); Ehalf=np.diag(np.sqrt(e))
    I=np.eye(n); M=I+B@J+Ehalf@G@Ehalf@J
    F=I+B+E+J.conj().T@(B+2*B@B)@J
    c=1+2*e.max()
    rhs=F+c*J.conj().T@Ehalf@G.conj().T@G@Ehalf@J
    diff=rhs-M.conj().T@M
    worst_psd=min(worst_psd,np.linalg.eigvalsh((diff+diff.conj().T)/2).min()/max(1,np.linalg.norm(rhs,2)))
    logm=2*np.linalg.slogdet(M)[1]
    logF=np.linalg.slogdet(F)[1]
    P=np.maximum(c*e-1,0)
    detbound=logF+P.sum()+2*np.linalg.slogdet(I+G)[1]
    worst=max(worst,logm-detbound)
    factor=np.linalg.slogdet(I+c*G@E@G.conj().T)[1]-np.linalg.slogdet(I+G@G.conj().T)[1]-P.sum()
    worst_factor=max(worst_factor,factor)
assert worst_psd>-1e-10
assert worst<1e-8
assert worst_factor<1e-8
print(f"PASS 2600 arbitrary-amplitude accretive fixtures; max excess logdet {worst:.8g}; min normalized PSD margin {worst_psd:.3g}; max factor excess {worst_factor:.8g}")
