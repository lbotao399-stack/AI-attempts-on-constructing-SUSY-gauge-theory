"""Finite normal soft projection score identity; not a physical deep-scale test."""
import numpy as np
rng=np.random.default_rng(20261230)
count=0
worst=0.
for n in range(8,28,2):
 for z in range(100):
    U=np.linalg.qr(rng.normal(size=(n,n))+1j*rng.normal(size=(n,n)))[0]
    eig=rng.uniform(0,1,n);eig[:z%5]=0.
    A=(U*eig)@U.conj().T
    B=np.eye(n)-A
    v=np.exp(rng.uniform(-10,-.5))
    V=(1-v)*A+v*np.eye(n)
    X=np.linalg.qr(rng.normal(size=(n,n))+1j*rng.normal(size=(n,n)))[0]
    def inv_reg(k,l):
        P=X[:,:k]@X[:,:k].conj().T
        return np.linalg.solve(V+l*P,np.eye(n))
    def psch(A):
        return np.linalg.eigvalsh((A+A.conj().T)/2)[0]>=-1e-8*max(1,np.linalg.norm(A,2))
    r0=inv_reg(n,1.);u=v*np.trace(B@r0).real/4
    for k,l in [(n//2,.25),(n//4,.0625),(max(1,n//8),.015625)]:
        r1=inv_reg(k,l);inc=r1-r0
        assert psch(inc)
        u+=v*np.trace(B@inc).real/4
        r0=r1
    inv=np.linalg.solve(V,np.eye(n));last=inv-r0
    assert psch(last)
    q=v*np.trace(B@last).real/4
    assert -1e-9<=q<=k/4+1e-9
    ans=v*np.trace(B@inv).real/4
    err=abs(ans-u-q)/max(1,abs(ans));worst=max(worst,err);assert err<1e-9
    count+=1
print(f"PASS {count} finite soft projection resolvent score telescopes; largest scaled error {worst:.3g}")
