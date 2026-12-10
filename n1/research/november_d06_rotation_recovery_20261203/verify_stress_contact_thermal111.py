"""Exact finite source and filter fixtures. Not a proof of interacting estimates."""
from itertools import product
from fractions import Fraction as F
import numpy as np

# Complex arithmetic over F_103[i] with i^2=-1 and genuine conjugation.
P=103; half=pow(2,-1,P)
def real(a): return np.stack([np.asarray(a,dtype=np.int64),np.zeros_like(a,dtype=np.int64)])
def cmul(a,b):
    return np.stack([(a[0]@b[0]-a[1]@b[1])%P,(a[0]@b[1]+a[1]@b[0])%P])
def ckron(a,b):
    return np.stack([(np.kron(a[0],b[0])-np.kron(a[1],b[1]))%P,
        (np.kron(a[0],b[1])+np.kron(a[1],b[0]))%P])
def tr(a): return a.transpose(0,2,1)
def adj(a): return tr(a)*np.array([1,-1])[:,None,None]%P
def equal(a,b): return np.array_equal(a%P,b%P)
x=real(np.array([[0,1],[1,0]]));z=real(np.diag([1,-1]))
y=real(np.zeros((2,2),dtype=int));y[1]=np.array([[0,-1],[1,0]])
i2=real(np.eye(2,dtype=int)); i4=real(np.eye(4,dtype=int))
ga=[ckron(x,i2),ckron(y,i2),ckron(z,x),ckron(z,y)]
c=cmul(ga[0],ga[2]);g5=cmul(cmul(ga[0],ga[1]),cmul(ga[2],ga[3]))
assert equal(tr(c),-c)
for g in ga:
    assert equal(cmul(tr(g),c),-cmul(c,g))
    assert equal(adj(g),g)
    assert equal(cmul(g,g),i4)

# Exact SU(2) unit quaternions, noncommuting binary tetrahedral subset.
def qm(q,r):
    a,b,c,d=map(int,q);u,v,w,t=map(int,r)
    return np.array([a*u-b*v-c*w-d*t,a*v+b*u+c*t-d*w,a*w-b*t+c*u+d*v,a*t+b*w-c*v+d*u])%P
def qi(q):return q*np.array([1,-1,-1,-1])%P
unit=np.array([1,0,0,0]); axes=np.eye(4,dtype=int)
qs=[v%P for v in axes]+[np.array(s)*half%P for s in product((-1,1),repeat=4)]
def adr(q):
    return np.column_stack([qm(qm(q,b),qi(q))[1:] for b in axes[1:]])%P
sites=list(product(range(2),repeat=4));idx={x:i for i,x in enumerate(sites)};n=12*len(sites)
def step(x,mu,s):return tuple((c+s*(i==mu))%2 for i,c in enumerate(x))
U={(x,mu):qs[(i*7+mu*3+i//3)%len(qs)] for i,x in enumerate(sites) for mu in range(4)}
def path(x,letters):
    q=unit.copy()
    for mu,sgn in letters:
        if sgn==1: q=qm(q,U[x,mu]);x=step(x,mu,1)
        else: x=step(x,mu,-1);q=qm(q,qi(U[x,mu]))
    return q
def Fcl(x,nu,mu):
    if nu==mu:return np.zeros(3,dtype=int)
    paths=[[(nu,1),(mu,1),(nu,-1),(mu,-1)],
           [(mu,1),(nu,-1),(mu,-1),(nu,1)],
           [(nu,-1),(mu,-1),(nu,1),(mu,1)],
           [(mu,-1),(nu,1),(mu,1),(nu,-1)]]
    return sum(path(x,t)[1:] for t in paths)*half%P
def cross(a):
    x,y,z=map(int,a);return np.array([[0,-z,y],[z,0,-x],[-y,x,0]])%P
def sl(x):return slice(idx[x]*12,(idx[x]+1)*12)
S=[np.zeros((2,n,n),dtype=np.int64) for _ in range(4)]
Ddir={};dplus={};dminus={};rot={}
for X in sites:
    for mu in range(4):
        Y=step(X,mu,1);R=adr(U[X,mu]);rot[X,mu]=R
        assert equal(real(R.T@R),real(np.eye(3,dtype=int)))
        R=(((-1 if mu==3 and X[mu]==1 else 1)*R)%P)
        S[mu][:,sl(X),sl(Y)]=real(np.kron(np.eye(4,dtype=int),R))
        pp=-(i4-ga[mu])*half%P;pm=-(i4+ga[mu])*half%P
        A=np.zeros((2,n,n),dtype=np.int64); B=A.copy()
        A[:,sl(X),sl(Y)]=ckron(pp,real(R));B[:,sl(Y),sl(X)]=ckron(pm,real(R.T))
        dplus[X,mu]=A;dminus[X,mu]=B
        Ddir[X,mu]=(R,pp,pm)
nabla=[(t-adj(t))*half%P for t in S]
C=ckron(real(np.eye(len(sites),dtype=int)),ckron(c,real(np.eye(3,dtype=int))))
G5=ckron(real(np.eye(len(sites),dtype=int)),ckron(g5,real(np.eye(3,dtype=int))))
cnt=nonzero=0
for X in (sites[0],sites[5],sites[-1]):
    for mu,nu in product(range(4),repeat=2):
        Y=step(X,mu,1)
        fd=(Fcl(X,nu,mu)-rot[X,mu]@Fcl(Y,nu,mu))%P
        L=cross(fd);R,pp,pm=Ddir[X,mu]
        dH=np.zeros((2,n,n),dtype=np.int64)
        dH[:,sl(X),sl(Y)]=ckron(pp,real(L@R%P))
        dH[:,sl(Y),sl(X)]=ckron(pm,real(-R.T@L%P))
        A=(dplus[X,mu]-dminus[X,mu])%P; N=nabla[nu]
        J=(-half*(cmul(A,N)+cmul(N,A))+half*half*dH)%P
        assert equal(cmul(tr(J),C),cmul(C,J))
        assert equal(adj(J),cmul(cmul(G5,J),G5))
        assert equal(tr(cmul(C,J)),-cmul(C,J))
        cnt+=1;nonzero+=int(np.any(fd))
assert nonzero>0

# Fixed polynomial moments: exact Chebyshev T and U coefficients from recurrence.
def polyadd(a,b):
    out=[F(0)]*max(len(a),len(b))
    for i,x in enumerate(a):out[i]+=x
    for i,x in enumerate(b):out[i]+=x
    return out
def twoxmul(a): # 2(1-z/2) a=(2-z)a
    return polyadd([2*x for x in a],[F(0)]+[-x for x in a])
def pmulneg(a):return [-v for v in a]
T=[[F(1)],[F(1),-F(1,2)]]
U=[[F(1)],[F(2),F(-1)]]
for t in range(2,15):
    T.append(polyadd(twoxmul(T[-1]),pmulneg(T[-2])))
    U.append(polyadd(twoxmul(U[-1]),pmulneg(U[-2])))
z=[F(1,17),F(2,17),F(5,17),F(9,17)]
c=[1/np.prod([u-v for v in z if v!=u],dtype=object) for u in z]
assert all(sum(w*(u**k) for w,u in zip(c,z))==0 for k in range(3))
nfilter=0
for pol in T+U:
    eval_=lambda zz,pol:sum(v*zz**i for i,v in enumerate(pol))
    assert sum(w*eval_(u,pol) for w,u in zip(c,z))==sum(w*sum(v*u**i for i,v in enumerate(pol) if i>=3) for w,u in zip(c,z))
    nfilter+=1

# Trace cyclic redistribution of two differences on a translation invariant
# scalar free G fixture, arbitrary nonsymmetric local L. Exact finite field.
N=12
G=np.array([[((i-j)%N)**2+3 for j in range(N)] for i in range(N)])%P
sh=np.roll(np.eye(N,dtype=int),1,axis=1);d=(sh-sh.T)*half%P
assert equal(real(G@d),real(d@G))
Lx=np.zeros((N,N),dtype=int);Ly=Lx.copy()
Lx[0,1]=2;Lx[1,0]=7;Ly[6,7]=5;Ly[7,6]=11
trp=lambda *arr: int(np.trace(np.linalg.multi_dot(arr)%P))%P
lhs=trp(G,(Lx@d+d@Lx)%P,G,(Ly@d+d@Ly)%P)
rhs=(2*trp(G@d%P,Lx,G@d%P,Ly)+trp(G,Lx,G@d@d%P,Ly)+trp(G@d@d%P,Lx,G,Ly))%P
assert lhs==rhs
print(f'PASS: {cnt} actual Wilson E14 finite matrix sources over F_103[i], {nonzero} nonzero actual curvature tangents; charge-self and gamma5 Hermiticity; {nfilter} exact even/odd lattice moment polynomials; free derivative redistribution.')
