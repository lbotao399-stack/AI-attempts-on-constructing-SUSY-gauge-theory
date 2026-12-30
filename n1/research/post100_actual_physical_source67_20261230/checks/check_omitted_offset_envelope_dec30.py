"""Independent finite numerical Gaussian check, not a physical probability proof."""
import numpy as np
rng=np.random.default_rng(157)
worst=-np.inf; min_margin=np.inf;cnt=0
def logint(T,A,y,diag,h,lin,beta):
    W=np.diag(diag)
    b=A@y+h
    H=T.T@W@T
    j=T.T@(lin-beta*W@b)
    return -.5*beta*b@W@b + lin@b + .5/beta*j@np.linalg.solve(H,j) -.5*np.linalg.slogdet(H)[1]
for n in range(3,11):
    for _ in range(250):
        p=int(rng.integers(1,n-1));k=int(rng.integers(1,n-p+1))
        U,_=np.linalg.qr(rng.normal(size=(n,p+k)))
        T=U[:,:p];A=U[:,p:]
        bad=rng.permutation(n)[:rng.integers(1,n)]
        good=np.ones(n,bool);good[bad]=False
        eta=np.ones(n);eta[bad]=10.**rng.uniform(-5,0,len(bad))
        y=rng.normal(size=k);h=np.zeros(n);h[bad]=rng.normal(size=len(bad))*10
        beta=10**rng.uniform(-1,2);q=1+rng.uniform(.01,3)
        lin=np.zeros(n);lin[good]=rng.normal(size=np.count_nonzero(good))*np.sqrt(beta)
        prime=eta.copy();prime[bad]/=2
        old=(1-1/q)*logint(T,A,y,eta,h,0*lin,beta)+logint(T,A,y,eta,h,q*lin,beta)/q
        new=.5*beta*np.dot(eta*h,h)+(1-1/q)*logint(T,A,y,prime,0*h,0*lin,beta)+logint(T,A,y,prime,0*h,q*lin,beta)/q
        assert old-new<2e-7*max(1,abs(old),abs(new)),(old,new)
        sqrtw=np.diag(np.sqrt(prime));L=sqrtw@T;P=L@np.linalg.solve(L.T@L,L.T)
        PG=np.diag(good.astype(float));M=PG@(np.eye(n)-P)@sqrtw@A
        C=PG@P@PG
        margin=np.linalg.eigvalsh(PG-(C+M@M.T)).min()
        assert margin>-1e-8
        worst=max(worst,old-new);min_margin=min(min_margin,margin);cnt+=1
print(f"PASS {cnt} omitted-only held-offset Gaussian fixtures; max log(lhs/rhs) {worst:.8g}; min ambient PSD margin {min_margin:.3g}")
