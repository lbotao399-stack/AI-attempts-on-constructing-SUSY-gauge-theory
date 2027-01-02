import itertools
import numpy as np
import sympy as sy
from scipy.linalg import eigh
I=sy.I
J=sy.Matrix([[0,1,0,0],[-1,0,0,0],[0,0,0,1],[0,0,-1,0]])
Gamma=sy.diag(1,1,-1,-1)
C=Gamma*J
g=[sy.Matrix([[0,0,0,-I],[0,0,-I,0],[0,I,0,0],[I,0,0,0]]),
sy.Matrix([[0,0,0,-1],[0,0,1,0],[0,1,0,0],[-1,0,0,0]]),
sy.Matrix([[0,0,-I,0],[0,0,0,I],[I,0,0,0],[0,-I,0,0]]),
sy.Matrix([[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]])]
for a in range(4):
    pin=g[a]*Gamma
    assert pin*J*pin.T==J
    assert pin*Gamma*pin.H==-Gamma
    assert pin*pin==-sy.eye(4)
    assert pin.H*pin==sy.eye(4)
    assert g[a].T*C==-C*g[a]
R=-C*g[3]
assert R.T==R and R*R==sy.eye(4)
assert J*g[3]*Gamma==R
for h in (-1,1):
    P=(sy.eye(4)+h*Gamma)/2; Q=(sy.eye(4)-h*Gamma)/2
    assert -R.T*C*P*R==C*Q
for m in range(25):
    b=m%2
    assert I**(b+m)*(-1)**(m*(m-1)//2)==(-1)**b
print('exact four spin pin, physical charge, bilinear and word reflection checks PASS')
N=2; M=2*N
sites=list(itertools.product(range(N),repeat=4)); ix={x:i for i,x in enumerate(sites)}
fine=list(itertools.product(range(M),repeat=4))
def shift(x,a,j,m):
    y=list(x); y[a]=(y[a]+j)%m; return tuple(y)
def reflect(x):
    y=list(x); y[3]=(-y[3])%M; return tuple(y)
sig=np.array([[[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]]],complex)
rng=np.random.default_rng(7319)
def su2(scale):
    a=rng.normal(size=3); a*=scale/np.linalg.norm(a)*rng.uniform(.2,1)
    t=np.linalg.norm(a)
    return np.cos(t)*np.eye(2)+1j*np.sin(t)*np.einsum('a,aij->ij',a/t,sig)
def adj(U):
    return np.array([[np.trace(sig[a]@U@sig[b]@U.conj().T).real/2 for b in range(3)] for a in range(3)])
Gm=[np.asarray(a,complex) for a in g]; G5=np.kron(np.eye(N**4),np.kron(np.asarray(Gamma,complex),np.eye(3)))
Cbig=np.kron(np.eye(N**4),np.kron(np.asarray(C,complex),np.eye(3)))
plus=[12*i+j for i in range(N**4) for j in range(6)]
def half(scale):
    return {(x,a):su2(scale) for x in fine for a in range(4) if (a==3 and x[3]<N) or (a!=3 and 0<x[3]<N)}
def glue(y,z,b):
    U={}
    for x in fine:
      for a in range(4):
        t=x[3]
        if a!=3 and t in (0,N): U[x,a]=b[x,a]
        elif (x,a) in y: U[x,a]=y[x,a]
        elif a==3: U[x,a]=z[reflect(shift(x,a,1,M)),a].conj().T
        else: U[x,a]=z[reflect(x),a]
    return U
def H(U):
    d=12*N**4; A=3*np.eye(d,dtype=complex)
    for a in range(4):
        V=np.zeros((d,d),complex)
        for x in sites:
            y=shift(x,a,1,N); p=tuple(2*v+1 for v in x)
            Uc=U[p,a]@U[shift(p,a,1,M),a]
            s=-1 if x[a]==(N//2-1 if a==3 else N//2) else 1
            V[12*ix[x]:12*ix[x]+12,12*ix[y]:12*ix[y]+12]=s*np.kron(np.eye(4),adj(Uc))
        GM=np.kron(np.eye(N**4),np.kron(Gm[a],np.eye(3)))
        A+=-(V+V.conj().T)/2+GM@(V-V.conj().T)/2
    R=G5@A
    assert np.max(np.abs(R-R.conj().T))<3e-14
    return R
def logweight(H,T):
    e,V=eigh(H)
    heat=(V*np.exp(2*T*e))@V.conj().T
    M=heat[np.ix_(plus,plus)]
    sign,log=np.linalg.slogdet(M); assert abs(sign-1)<1e-8
    Dt=(np.eye(len(e))+G5@(V*np.tanh(T*e))@V.conj().T)/2
    assert np.max(np.abs((Cbig@Dt).T+Cbig@Dt))<1e-11
    s,ld=np.linalg.slogdet(Dt); assert abs(s-1)<1e-8
    err=abs(log-(len(e)*np.log(2)+ld+np.log(np.cosh(T*e)).sum()))
    assert err<2e-8,err
    return log/2
for scale in (0.15,0.00005):
    b={(x,a):su2(scale) for x in fine for a in range(3) if x[3] in (0,N)}
    X=[half(scale) for _ in range(3)]
    for T in (.1,.7):
        L=np.empty((3,3))
        for i,j in itertools.product(range(3),repeat=2):
            L[i,j]=logweight(H(glue(X[i],X[j],b)),T)
        assert np.max(np.abs(L-L.T))<1e-8
        K=np.exp(L-(np.diag(L)[:,None]+np.diag(L)[None,:])/2)
        ev=np.linalg.eigvalsh((K+K.T)/2)
        print('scale',scale,'T',T,'normalized kernel eigenvalues',ev)
        assert ev.min()>-1e-8
print('literal glued heat scalar + determinant check PASS; numerical diagnostics only')
