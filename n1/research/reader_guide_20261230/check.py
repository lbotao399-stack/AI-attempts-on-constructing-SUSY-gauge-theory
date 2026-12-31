"""Numerical check of the finite-lattice formulas in the article (N=2 and N=3 sites per direction, SU(2) adjoint).
Not a proof. Run: python3 -I check.py"""
import numpy as np, itertools
rng=np.random.default_rng(1)
s=[np.array([[0,1],[1,0]],complex),np.array([[0,-1j],[1j,0]]),np.array([[1,0],[0,-1]],complex)]
def su2(eps):
    v=rng.normal(size=3)*eps; n=np.linalg.norm(v); return np.cos(n)*np.eye(2)+1j*np.sin(n)/max(n,1e-30)*sum(a*b for a,b in zip(v,s))
def Ad(g): return np.array([[0.5*np.trace(s[a]@g@s[b]@g.conj().T).real for b in range(3)] for a in range(3)])
z=np.zeros((2,2)); e=np.eye(2)
g=[np.block([[z,-1j*x],[1j*x,z]]) for x in s]+[np.block([[z,e],[e,z]]).astype(complex)]
g5=np.diag([1,1,-1,-1]).astype(complex)
assert np.allclose(g[0]@g[1]@g[2]@g[3],g5) or np.allclose(g[0]@g[1]@g[2]@g[3],-g5)
# charge conjugation: C g C^-1 = -g^T
A=np.concatenate([np.kron(np.eye(4),x.T)+np.kron(x.T,np.eye(4)) for x in g])   # vec form of C g + g^T C = 0
C=np.linalg.svd(A)[2][-1].conj().reshape(4,4); C/=abs(np.linalg.det(C))**.25
assert all(np.allclose(C@x+x.T@C,0) for x in g) and np.allclose(C.T,-C) and np.allclose(C@g5,g5.T@C)
def pf(M):
    M=M.copy(); n=len(M); r=1+0j
    for k in range(0,n-1,2):
        p=k+1+np.argmax(abs(M[k,k+1:]))
        if p!=k+1: M[[k+1,p]]=M[[p,k+1]]; M[:,[k+1,p]]=M[:,[p,k+1]]; r=-r
        r*=M[k,k+1]; t=M[k,k+2:]/M[k,k+1]
        M[k+2:,k+2:]+=np.outer(t,M[k+2:,k+1])-np.outer(M[k+2:,k+1],t)
    return r
def build(N,eps):
    X=list(itertools.product(range(N),repeat=4)); ix={x:i for i,x in enumerate(X)}; n=len(X)
    U={(x,i):Ad(su2(eps)) for x in X for i in range(4)}
    step=lambda x,i: tuple((x[j]+(j==i))%N for j in range(4))
    T=[]
    for i in range(4):
        t=np.zeros((3*n,3*n))
        for x in X:
            y=step(x,i); sg=-1 if x[i]==N-1 else 1; t[3*ix[x]:3*ix[x]+3,3*ix[y]:3*ix[y]+3]=sg*U[x,i]
        T.append(t)
    ep=max(np.linalg.norm(U[x,i]@U[step(x,i),j]-U[x,j]@U[step(x,j),i],2) for x in X for i in range(4) for j in range(i))
    I=np.eye(3*n); W=np.kron(np.eye(4),-I+sum(I-(t+t.T)/2 for t in T)).astype(complex)+sum(np.kron(g[i],(T[i]-T[i].T)/2) for i in range(4))
    G5=np.kron(g5,I); CC=np.kron(C,I); return n,ep,W,G5,CC,T
for N,epss in ((2,(0.001,0.01,0.3)),(3,(0.001,))):
    for eps in epss:
        n,ep,W,G5,CC,TT=build(N,eps); H=G5@W; assert np.allclose(H,H.conj().T)
        w,v=np.linalg.eigh(H); sg=v@np.diag(np.sign(w))@v.conj().T; one=np.eye(len(H)); D=(one+G5@sg)/2
        gap=(w**2).min(); ok=gap>=1-30*ep-1e-9
        # expansion of H^2 used in Proposition 1
        T=TT; I3=np.eye(len(T[0])); u=[I3-(x+x.T)/2 for x in T]; q=[(x-x.T)/2 for x in T]; cm=lambda a,b:a@b-b@a
        E=np.kron(np.eye(4),I3+sum(u[i]@u[j] for i in range(4) for j in range(4) if i!=j)).astype(complex)
        E+=sum(np.kron(g[i],cm(u[j],q[i])) for i in range(4) for j in range(4) if i!=j)-sum(np.kron(g[i]@g[j],cm(q[i],q[j])) for i in range(4) for j in range(i+1,4))
        ex=np.abs(E-H@H).max()
        gw=np.abs(G5@D+D@G5-2*D@G5@D).max(); skew=np.abs(CC@D+(CC@D).T).max()
        S=np.linalg.inv(D)-one; ch=np.abs(G5@S+S@G5).max()
        nu=np.trace(G5@(one-D)).real; rp=(w>0).sum()
        line=f"N={N} eps(plaq)={ep:.4f} min H^2={gap:.4f} bound={1-30*ep:.4f} ok={ok} |H|={abs(w).max():.2f} expansion={ex:.1e} GW={gw:.1e} skew={skew:.1e} chir={ch:.1e} index={nu:.3f} 6N^4-r={6*n-rp}"
        if N==2:
            p1=pf(CC); r=[pf(CC@(m*one+(1-m)*D))/p1 for m in (1,.5,.1,0)]; d=[np.linalg.det(m*one+(1-m)*D) for m in (1,.5,.1,0)]
            line+=f" Pf(m)/Pf(1)={[f'{x.real:.2e}{x.imag:+.0e}i' for x in r]} Pf^2/det-1={max(abs(x*x/y-1) for x,y in zip(r,d)):.1e} minRe eig D={np.linalg.eigvals(D).real.min():.3f}"
        print(line,flush=True)

# rough fields (outside the regular region): index of the adjoint operator, N=2
out=[]
for k in range(40):
    n,ep,W,G5,CC,_=build(2,3.0); w=np.linalg.eigvalsh(G5@W); out.append((int(6*n-(w>0).sum()),round(float(abs(w).min()),3)))
print("rough fields, (index, min|H|):",out)

# constant abelian flux, one unit in the planes 12 and 34, colour component of charge q: index should be q^2 per component
def fluxH(N,q):
    X=list(itertools.product(range(N),repeat=4)); ix={x:i for i,x in enumerate(X)}; n=len(X); T=[]
    for i in range(4):
        t=np.zeros((n,n),complex)
        for x in X:
            f=2*np.pi*q/N**2; ph=0
            if i in (0,2):
                ph=-f*x[i+1]                     # A_1=-f x_2
            elif x[i]==N-1: ph=f*N*x[i-1]        # transition function
            y=tuple((x[j]+(j==i))%N for j in range(4)); t[ix[x],ix[y]]=(-1 if x[i]==N-1 else 1)*np.exp(1j*ph)
        T.append(t)
    I=np.eye(n); P=T[0]@T[1]@T[0].conj().T@T[1].conj().T
    assert np.allclose(P,P[0,0]*I)               # the plaquette is constant
    W=np.kron(np.eye(4),-I+sum(I-(t+t.conj().T)/2 for t in T)).astype(complex)+sum(np.kron(g[i],(T[i]-T[i].conj().T)/2) for i in range(4))
    w=np.linalg.eigvalsh(np.kron(g5,I)@W); return int(2*n-(w>0).sum()),round(float(abs(w).min()),3)
for N in (4,5):
    r={q:fluxH(N,q) for q in (0,1,-1,2,-2)}
    print(f"flux N={N}: (index, min|H|) by charge {r}; doublet {r[1][0]+r[-1][0]}, adjoint {r[0][0]+r[2][0]+r[-2][0]}")
