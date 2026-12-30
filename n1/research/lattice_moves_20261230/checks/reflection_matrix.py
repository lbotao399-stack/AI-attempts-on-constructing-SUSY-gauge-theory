"""Check the reflection covariance of the Majorana matrix of U01 on n^4 sites with random links."""
import sys, itertools, numpy as np
n=int(sys.argv[1]); rng=np.random.default_rng(int(sys.argv[2]))
I=1j
g=[np.array(x,complex) for x in ([[0,0,0,-I],[0,0,-I,0],[0,I,0,0],[I,0,0,0]],[[0,0,0,-1],[0,0,1,0],[0,1,0,0],[-1,0,0,0]],[[0,0,-I,0],[0,0,0,I],[I,0,0,0],[0,-I,0,0]],[[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]])]
g5=np.diag([1,1,-1,-1]).astype(complex); J=np.array([[0,1,0,0],[-1,0,0,0],[0,0,0,1],[0,0,-1,0]],complex); C=-J@g5
B=[np.array([[0,I],[I,0]]),np.array([[0,1],[-1,0]],complex),np.array([[I,0],[0,-I]])]
S=list(itertools.product(range(n),repeat=4)); ix={s:i for i,s in enumerate(S)}
adv=lambda s,m,k=1: tuple((c+k)%n if a==m else c for a,c in enumerate(s))
def su2():
    v=rng.normal(size=4); v/=np.linalg.norm(v); return np.array([[v[0]+I*v[1],v[2]+I*v[3]],[-v[2]+I*v[3],v[0]-I*v[1]]])
U={(s,m):su2() for s in S for m in range(4)}
Ad=lambda u: np.array([[-.5*np.trace(B[a]@u@B[b]@u.conj().T).real for b in range(3)] for a in range(3)])
V=len(S)
def shift(U,m):
    M=np.zeros((V,3,V,3))
    for s in S: M[ix[s],:,ix[adv(s,m)],:]=(-1 if s[m]+1==n else 1)*Ad(U[s,m])
    return M.reshape(3*V,3*V)
# slot order here: spin x (site,color)
def maj(U,mass):
    one=np.eye(3*V); X=-np.kron(np.eye(4),one).astype(complex)
    for m in range(4):
        T=shift(U,m); X+=np.kron(np.eye(4),one-.5*(T+T.T))+np.kron(g[m],.5*(T-T.T))
    H=np.kron(g5,one)@X; w,v=np.linalg.eigh(H); sg=(v*np.sign(w))@v.conj().T
    D=.5*(np.eye(12*V)+np.kron(g5,one)@sg); return np.kron(C,one)@(mass*np.eye(12*V)+(1-mass)*D), abs(w).min()
mass=.13; A,gap=maj(U,mass)
for mu in range(4):
    r=lambda s: tuple((-c)%n if a==mu else c for a,c in enumerate(s))
    Ur={(s,m):(U[r(s),m] if m!=mu else U[adv(r(s),mu,-1),mu].conj().T) for s in S for m in range(4)}
    P=np.zeros((V,V))
    for s in S: P[ix[s],ix[r(s)]]=-1 if s[mu]==0 else 1
    T=np.kron(C@g[mu],np.kron(P,np.eye(3)))
    Ar,_=maj(Ur,mass); X=T.T@A.conj()@T
    print(mu,'gap %.3f'%gap,'|A^r + T^t conj(A) T| = %.1e'%abs(Ar+X).max(),' with the other sign %.1e'%abs(Ar-X).max())
