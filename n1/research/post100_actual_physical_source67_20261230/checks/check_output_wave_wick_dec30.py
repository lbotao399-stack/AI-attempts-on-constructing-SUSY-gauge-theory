"""Independent finite Fock-space sign check of the output-wave representation.
This tests exterior algebra, not the physical path estimates or a continuum.
"""
import itertools
import numpy as np
from scipy.linalg import expm

def creation(n,v):
    A=np.zeros((1<<n,1<<n),complex)
    for mask in range(1<<n):
        for i in range(n):
            if not (mask>>i)&1:
                A[mask|(1<<i),mask]+=v[i]*(-1)**((mask&((1<<i)-1)).bit_count())
    return A

def annihilation(n,row):
    return creation(n,row).T

def exterior(n,G):
    W=np.zeros((1<<n,1<<n),complex); inds=[tuple(i for i in range(n) if (m>>i)&1) for m in range(1<<n)]
    for i,x in enumerate(inds):
        for j,y in enumerate(inds):
            if len(x)==len(y):
                W[i,j]=np.linalg.det(G[np.ix_(x,y)]) if x else 1
    return W

def graph(n,V):
    v=np.zeros(1<<n,complex);r=V.shape[1]
    for inds in itertools.combinations(range(n),r):
        m=sum(1<<i for i in inds);v[m]=np.linalg.det(V[list(inds),:])
    return v

rng=np.random.default_rng(1937)
count=0;worst=0
for n,r in [(3,1),(4,2),(5,2),(5,3)]:
    H=np.diag([1]*r+[0]*(n-r)); I=np.eye(n)
    for rep in range(7):
        U,_=np.linalg.qr(rng.normal(size=(n,n))+1j*rng.normal(size=(n,n)))
        P=U@np.diag([1]*(n//2)+[0]*(n-n//2))@U.conj().T
        Y=(I-H)@(rng.normal(size=(n,n))+1j*rng.normal(size=(n,n)))@H/5
        V0=(I+Y)[:,:r]; psi0=graph(n,V0)
        z=(rng.normal()+1j*rng.normal())/8
        G=expm(-z*(P-I/2)); Gi=np.linalg.inv(G)
        D=G[:r,:]@V0
        V=G@V0@np.linalg.inv(D)
        O=V@I[:r,:]
        det=np.linalg.det(D)
        psi=graph(n,V)
        assert np.linalg.norm(exterior(n,G)@psi0-det*psi)<1e-10
        PP=(I-O)@G@(I-H); QQ=H@Gi@O; KK=H@Gi@O@G@(I-H)
        for length in range(7):
            for _ in range(20):
                words=[]
                for t in rng.integers(0,2,size=length):
                    u=rng.normal(size=n)+1j*rng.normal(size=n)
                    words.append((int(t),(I-H)@u if t==0 else u@H))
                def ref(W):
                    x=psi0
                    for k,v in reversed(W):
                        x=(creation(n,v) if k==0 else annihilation(n,v))@x
                    return exterior(n,G)@x
                def pred(W):
                    if not W:return psi
                    k,v=W[0]
                    ans=(creation(n,PP@v) if k==0 else annihilation(n,v@QQ))@pred(W[1:])
                    for j,(t,w) in enumerate(W[1:],start=1):
                        if k==t:continue
                        c=w@KK@v if k==0 else -v@KK@w
                        ans+=(-1)**(j-1)*c*pred(W[1:j]+W[j+1:])
                    return ans
                x=ref(words);y=det*pred(words)
                err=np.linalg.norm(x-y)/max(1,np.linalg.norm(x),np.linalg.norm(y))
                assert err<2e-10,(n,r,length,err)
                worst=max(worst,err);count+=1
print(f"PASS {count} random exact-identity Fock-space fixtures at complex wave, relative numerical error {worst:.3g}")
