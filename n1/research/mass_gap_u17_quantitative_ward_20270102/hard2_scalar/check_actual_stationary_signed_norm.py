from fractions import Fraction as F
import random
r=random.Random(488)
for _ in range(500):
    # Exact scalar analogue of each diagonal alias identity. Positive fine
    # K_l and κ, arbitrary signed F_l. K' is the Schur stationary coefficient.
    L=r.choice([3,5]); kappa=F(r.randrange(1,6),r.randrange(1,6))
    Ks=[F(r.randrange(1,8),r.randrange(1,8)) for _ in range(4)]
    fs=[F(r.randrange(-4,5),r.randrange(1,8)) for _ in Ks]
    b=F(r.randrange(-9,10),r.randrange(1,5))
    kp=1/(1/kappa+sum(f*f/(L**4*k) for f,k in zip(fs,Ks)))
    As=[f*kp*b/(L**4*k) for f,k in zip(fs,Ks)]
    residual=sum(f*a for f,a in zip(fs,As))-b
    assert residual==-kp*b/kappa
    assert sum(L**4*k*a*a for k,a in zip(Ks,As))+kappa*residual**2==kp*b*b
# arbitrary oriented finite rooted tree; actual stored reversed edges allowed
for _ in range(500):
    n=15
    edges=[(r.randrange(i),i) for i in range(1,n)]
    stored=[e if r.randrange(2) else e[::-1] for e in edges]
    old=[F(r.randrange(-5,6)) for _ in edges]
    theta=[F(0)]*n
    for (p,c),e,a in zip(edges,stored,old):
        theta[c]=theta[p]+(a if e==(p,c) else -a)
    assert theta[0]==0
    assert all(a-(theta[y]-theta[x])==0 for (x,y),a in zip(stored,old))
print("PASS 500 exact rational stationary alias norms and 500 oriented root-tree gauges")
