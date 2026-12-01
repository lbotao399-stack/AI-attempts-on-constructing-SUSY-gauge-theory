"""Exact nonzero witness in Q(i) via reduction mod 65537 of Stage30 Abelian fixtures."""
from itertools import product,combinations
from math import isqrt
import numpy as np

P=65537; ii=256
assert ii*ii%P==P-1
assert all(P%j for j in range(2,isqrt(P)+1))
Inv=lambda a:pow(int(a)%P,-1,P)
r=lambda a,b:a*Inv(b)%P
eye=lambda n:np.eye(n,dtype=np.int64)
zero=lambda *dims:np.zeros(dims,dtype=np.int64)
p=np.array([[0,1],[1,0]],dtype=np.int64)
q=np.array([[0,-ii],[ii,0]],dtype=np.int64)
s=np.diag([1,-1]).astype(np.int64)
spin=[np.kron(p,p),np.kron(p,q),np.kron(p,s),np.kron(q,eye(2))]
C=spin[0]@spin[2]%P
Ci=(-C)%P
assert np.array_equal(C@Ci%P,eye(4))
Pm=[((eye(4)-g)*Inv(2))%P for g in spin]
Pp=[((eye(4)+g)*Inv(2))%P for g in spin]
adj=np.array([[[0,0,0],[0,0,-1],[0,1,0]],
              [[0,0,1],[0,0,0],[-1,0,0]],
              [[0,-1,0],[1,0,0],[0,0,0]]],dtype=np.int64)%P
S=np.array([[1,1,0],[-ii,ii,0],[0,0,1]],dtype=np.int64)%P
Si=np.array([[Inv(2),r(ii,2),0],[Inv(2),r(-ii,2),0],[0,0,1]],dtype=np.int64)%P
assert np.array_equal(S@Si%P,eye(3))
X=(0,0,0,0);Y=(1,1,1,1)
e=((0,0,1,1),2); f=((0,0,1,2),2)
sites=list(product(range(3),repeat=4)); siteid={x:i for i,x in enumerate(sites)}
def hop(x,mu,sg): return tuple((a+(sg if j==mu else 0))%3 for j,a in enumerate(x))
marks={(hop(X,2,1),1),(hop(Y,2,1),1)}
def seam(x,k):return -1 if k==0 and x[0]==2 else 1
def xyz(x): return slice(4*siteid[x],4*(siteid[x]+1))
def fundphase(u):
    # Rational fundamental phase exp(2 atan(u) * (−i sigma3)).
    den=Inv(1+u*u)
    return (1-u*u)*den%P,2*u*den%P
def scalar(z,c):
    co,si=z; co,si=(co*co-si*si)%P,(2*co*si)%P
    if c==0:return (co+ii*si)%P
    if c==1:return (co-ii*si)%P
    return 1
def W(z):
    c,s=z; c,s=(c*c-s*s)%P,(2*c*s)%P; return np.array([[c,-s,0],[s,c,0],[0,0,1]],dtype=np.int64)%P

def solve(A,B):
    A=A.copy(); B=B.copy(); n=len(A)
    for j in range(n):
        nz=np.flatnonzero(A[j:,j])
        if not len(nz): raise ArithmeticError("bad prime: singular reduction")
        i=j+nz[0]
        if i!=j: A[[i,j]]=A[[j,i]]; B[[i,j]]=B[[j,i]]
        p=Inv(A[j,j]); A[j,j:]=A[j,j:]*p%P; B[j,:]=B[j,:]*p%P
        d=A[j+1:,j].copy()
        A[j+1:,j:]=(A[j+1:,j:]-d[:,None]*A[j,j:])%P
        B[j+1:,:]=(B[j+1:,:]-d[:,None]*B[j,:])%P
    for j in range(n-1,-1,-1): B[j,:]=(B[j,:]-A[j,j+1:]@B[j+1:,:])%P
    return B

def build(U,c):
    # 324 spin-site coordinates in one complex charge sector.
    D=eye(324)*(4-r(1,2592))
    q=zero(4,324); qt=zero(324,4)
    for x in sites:
        v=X; pf,pb=1,1
        for k,nn in enumerate(x):
            for _ in range(nn):
                z=U.get((v,k),(1,0)); a=scalar(z,c)*seam(v,k)
                pf=pf*a%P; pb=pb*Inv(a)%P
                v=hop(v,k,1)
        q[:,xyz(x)]=eye(4)*pf*Inv(9)%P
        qt[xyz(x),:]=eye(4)*pb*Inv(9)%P
        for k in range(4):
            y=hop(x,k,1)
            a=scalar(U.get((x,k),(1,0)),c)*seam(x,k)
            D[xyz(x),xyz(y)]-=a*Pm[k]
            D[xyz(y),xyz(x)]-=Inv(a)*Pp[k]
    D%=P
    return D,(D+qt@q)%P

def clover_neutral(x,U):
    # F^3 = 1/2 sum sin(fundamental plaquette angle), since T3=-i sigma3/2.
    out=zero(4,4)
    for i,j in combinations(range(4),2):
        cyc=((i,1),(j,1),(i,-1),(j,-1))
        zz=0
        for k in range(4):
            p=x; z=1; iz=1
            for mu,sg in cyc[k:]+cyc[:k]:
                qq=hop(p,mu,sg)
                co,si=U.get((p if sg==1 else qq,mu),(1,0))
                a=(co+ii*si)%P
                z=z*(a if sg==1 else Inv(a))%P
                iz=iz*(Inv(a) if sg==1 else a)%P
                p=qq
            zz+=(z-iz)*Inv(2*ii)%P
        out+=(spin[i]@spin[j]%P)*(zz*Inv(2)%P)
    return out%P

near=sorted({X,*[hop(X,i,s) for i in range(4) for s in (1,-1)]})
ip=np.concatenate([np.arange(xyz(x).start,xyz(x).stop) for x in near])
xi=np.arange(12*near.index(X),12*(near.index(X)+1))
nearC=zero(324,len(ip))
for k,x in enumerate(near): nearC[xyz(x),4*k:4*(k+1)]=Ci
nearY=zero(324,4)
neutral=None
def evaluate(U):
    global neutral
    if neutral is None:
        D,L=build(U,2)
        nearY[xyz(Y),:]=Ci@clover_neutral(Y,U).T%P
        neutral=(solve(D,nearY),solve(L,nearC))
        assert np.array_equal(D@neutral[0]%P,nearY)
        assert np.array_equal(L@neutral[1]%P,nearC)
    Kdiag=[]
    for c in (0,1):
        _,L=build(U,c)
        z=solve(L,nearC)
        assert np.array_equal(L@z%P,nearC)
        Kdiag.append(z[ip,:])
    Kdiag.append(neutral[1][ip,:])
    # Reconstruct original real-adjoint color coordinates.
    K=sum(np.kron(Kdiag[c],S[:,c,None]@Si[c,None,:]%P) for c in range(3))%P
    assert not np.any((K+K.T)%P)
    z=zero(len(near)*12,4)
    z[2::3]=neutral[0][ip]
    cubic=zero(4,len(z))
    for mu in range(4):
        for sg in (1,-1):
            u=X if sg==1 else hop(X,mu,-1)
            v=hop(u,mu,1)
            W0=W(U.get((u,mu),(1,0))); sign=seam(u,mu)
            n0,n1=near.index(u),near.index(v)
            ids=np.r_[np.arange(12*n0,12*(n0+1)),np.arange(12*n1,12*(n1+1))]
            for a in range(3):
                H=adj[a] if sg==1 else sum(int(W0[b,a])*adj[b] for b in range(3))%P
                T=zero(24,24)
                T[:12,12:]=np.kron((-C@Pm[mu])%P,(sign*H@W0)%P)
                T[12:,:12]=np.kron((-C@Pp[mu])%P,(-sign*W0.T@H)%P)
                T%=P
                assert not np.any((T+T.T)%P)
                B=zero(4,12); B[:,a::3]=spin[mu]%P
                # Reduce each chained multiplication at once to avoid machine overflow.
                cubic[:,ids]+=(B@(K[np.ix_(xi,ids)]@(T-T.T)%P))%P
                cubic[:,xi]+=(B*np.sum(T*K[np.ix_(ids,ids)])%P)%P
                cubic%=P
    return cubic@z*Inv(4)%P

# Coherent specialization of ONE z, not independent rational angle fits:
# z0=(1-v²+2 i v)/(1+v²), v=1/2000. Our tuple (c,s) encodes diag(c−i s,c+i s).
z0=fundphase(r(1,2000))
def phasepow(n):
    c,s=z0
    if n<0: s=(-s)%P
    a,b=1,0
    for _ in range(abs(n)):
        a,b=(a*c-b*s)%P,(a*s+b*c)%P
    return int(a),int(b)
def field(s,t):
    return {**{mark:phasepow(6) for mark in marks}, e:phasepow(-6*s), f:phasepow(-7*t)}
data=[evaluate(field(s,t)) for s,t in ((0,0),(1,0),(0,1),(1,1))]
delta=(data[3]-data[2]-data[1]+data[0])%P
print("prime",P,"i residue",ii,"coherent z0 residue",(z0[0]+ii*z0[1])%P)
print("corner component (2,0)",*[int(a[2,0]) for a in data])
print("mixed 4x4 residue",delta.tolist())
assert delta[2,0] != 0
