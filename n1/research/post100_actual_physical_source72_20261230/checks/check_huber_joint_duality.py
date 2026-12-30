"""Finite numerical check of the joint deterministic Huber contraction."""
import numpy as np
rng=np.random.default_rng(20261230)
count=0
worst=0.
def huber(x,t):
    r=np.linalg.norm(x.reshape(-1,3),axis=1)
    return np.where(r<=t,r*r/2,t*r-t*t/2).sum()
for n in range(2,14):
    for _ in range(100):
        m=int(rng.integers(1,n+1));b=int(rng.integers(1,n+1))
        A=rng.normal(size=(3*m,3*n))
        B=rng.normal(size=(3*m,3*b))
        d=1+rng.uniform(0,.7)
        norm=np.linalg.norm(np.column_stack([A,B]),2)
        A*=d/norm;B*=d/norm
        c=max(1e-10,max(sum(np.linalg.norm(A[3*q:3*q+3,3*p:3*p+3],2) for q in range(m)) for p in range(n)))
        t=np.exp(rng.uniform(-3,2));tp=t/c
        x=rng.normal(size=3*n)*np.exp(rng.uniform(-3,3))
        g=rng.normal(size=3*b)*np.exp(rng.uniform(-3,3))
        lhs=huber(A@x+B@g,tp)
        rhs=d*d*(huber(x,t)+np.linalg.norm(g)**2/2)
        assert lhs<=rhs+1e-10*max(1,rhs)
        worst=max(worst,lhs/max(1e-100,rhs));count+=1
print(f"PASS {count} finite joint vector Huber checks; maximum lhs/rhs {worst:.6g}")
