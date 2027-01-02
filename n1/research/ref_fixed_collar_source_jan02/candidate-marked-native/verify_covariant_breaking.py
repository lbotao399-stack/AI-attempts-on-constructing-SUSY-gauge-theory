"""Exact free-word cube holonomy and dyadic nonlinear covariant remainder checks.
Quaternion convention q=w+i sigma.v, product cross term MINUS. No physical inverse.
"""
from itertools import product, permutations
import numpy as np
import sympy as S
exec(open('verify_flat_constant_fierz.py').read().split('checks=0')[0])
g=[np.array(x,dtype=complex) for x in g]
zero=(0,0,0);e=[tuple(int(i==j) for i in range(3)) for j in range(3)]
def add(x,y):return tuple(a+b for a,b in zip(x,y))
def path(seq,start=zero):
    w=[];x=start
    for i in seq:w.append((x,i,1));x=add(x,e[i])
    return w
def inv(w):return [(x,i,-a) for x,i,a in reversed(w)]
def red(w):
    out=[]
    for x,i,a in w:
        if out and out[-1]==(x,i,-a):out.pop()
        else:out.append((x,i,a))
    return out
def loop(i,j,x=zero):return path([i,j],x)+inv(path([j,i],x))
def conj(i,w):return path([i])+w+inv(path([i]))
seq=[[0,1,2],[1,0,2],[1,2,0],[2,1,0],[2,0,1],[0,2,1]]
ratios=[red(path(a)+inv(path(b))) for a,b in zip(seq,seq[1:]+seq[:1])]
expected=[loop(0,1),conj(1,loop(0,2,e[1])),loop(1,2),conj(2,loop(1,0,e[2])),loop(2,0),conj(0,loop(2,1,e[0]))]
assert ratios==[red(x) for x in expected]
assert red(sum(expected,[]))==[]
print('PASS six exact free-group cube factors and telescoping.')
rng=np.random.default_rng(2027)
units=np.array([tuple(s*int(i==j) for i in range(4)) for j in range(4) for s in [-1,1]]+list(product([-0.5,0.5],repeat=4)))
def qmul(a,b):
    w,x=a[...,:1],a[...,1:];v,y=b[...,:1],b[...,1:]
    return np.concatenate((w*v-np.sum(x*y,axis=-1,keepdims=True),w*y+v*x-np.cross(x,y)),axis=-1)
def qi(a):
    return a*np.array([1,-1,-1,-1])
def ad(a,v):
    # v can have spin dimension before final color slot.
    pure=np.concatenate((np.zeros(v.shape[:-1]+(1,),dtype=v.dtype),v),axis=-1)
    if pure.ndim>a.ndim:a=np.expand_dims(a,axis=-2)
    return qmul(qmul(a,pure),qi(a))[...,1:]
def rt(A,i,d=1):return np.roll(A,-d,axis=i)
def spin(M,lam):return np.einsum('ab,...bc->...ac',M,lam)
def mul(F,M,lam):return np.einsum('...c,...ac->...a',F,spin(M,lam))
def check(N):
    raw=2*N
    U=units[rng.integers(len(units),size=(4,raw,raw,raw,raw))]
    lam=rng.integers(-2,3,(N,N,N,N,4,3))+1j*rng.integers(-2,3,(N,N,N,N,4,3))
    sl=(slice(1,None,2),)*4+(slice(None),)
    P={(i,j):qmul(qmul(qmul(U[i],rt(U[j],i)),qi(rt(U[i],j))),qi(U[j])) for i,j in product(range(4),repeat=2)}
    F={k:q[...,1:] for k,q in P.items()}
    for i,j in product(range(4),repeat=2):assert np.array_equal(F[i,j],-F[j,i])
    def R(A,i,d=1):
        if d==1:return ad(U[i],rt(A,i))
        if d==-1:return ad(qi(rt(U[i],i,-1)),rt(A,i,-1))
        z=A
        for _ in range(abs(d)):z=R(z,i,1 if d>0 else -1)
        return z
    V=[qmul(U[i],rt(U[i],i))[sl] for i in range(4)]
    def Sft(A,i,d=1,ap=True):
        if d==1:z=ad(V[i],rt(A,i));at=N//2
        else:z=ad(qi(rt(V[i],i,-1)),rt(A,i,-1));at=(N//2+1)%N
        if ap:
            ix=[slice(None)]*z.ndim;ix[i]=at;z[tuple(ix)]*=-1
        return z
    # Direct differentiated Wilson log per raw positive link, beta factored out.
    # Face at z: derivative scalar((0,ea)P). Opposite face z-ej:
    # P=U_i(q)U_j(q+ei)U_i(z)^-1 U_j(q)^-1.
    # derivative inverse=-U_i(z)^-1(0,ea).
    for i in range(4):
        for a in range(3):
            v=np.zeros(4);v[a+1]=1
            slope=np.zeros(U.shape[1:-1])
            for j in range(4):
                if i==j:continue
                slope+=qmul(v,P[i,j])[...,0]
                # literal derivative at z of opposite face
                q1=rt(U[i],j,-1);q2=rt(rt(U[j],i),j,-1);q4=qi(rt(U[j],j,-1))
                dq=-qmul(qmul(qmul(q1,q2),qmul(qi(U[i]),v)),q4)
                slope+=dq[...,0]
            exp=-sum((F[i,j]-R(F[i,j],j,-1))[...,a] for j in range(4))
            assert np.array_equal(slope,exp),np.max(np.abs(slope-exp))
    # Exact covariance of direct current product.
    for m,r,s in product(range(4),repeat=3):
        M=g[r]@g[s]@g[m]
        assert np.array_equal(rt(mul(F[r,s][sl],M,lam),m,-1),mul(R(F[r,s],m,-2)[sl],M,Sft(lam,m,-1,False)))
    # Arbitrary D response tests purely algebraic identity; actual D estimate separate.
    Dl=lam+sum(spin(g[i],Sft(lam,i)-lam) for i in range(4))
    R2=Dl-sum(spin(g[i],Sft(lam,i)-lam)/2 for i in range(4))
    shape=lam.shape[:-1];lhs=np.zeros(shape,complex);rhs=np.zeros(shape,complex)
    bsum=np.zeros(shape,complex);fsum=np.zeros(shape,complex)
    for m,n in product(range(4),repeat=2):
        lhs+=4*mul((F[m,n]-R(F[m,n],n,-1))[sl],g[m],lam)
    for r,s in product(range(4),repeat=2):
        f=F[r,s][sl]
        lhs+=2*mul(f,g[r]@g[s],Dl)
        rhs+=2*mul(f,g[r]@g[s],R2)
        for m in range(4):
            M=g[r]@g[s]@g[m];fm=R(F[r,s],m,-2)[sl]
            lhs-=mul(f,M,lam)-rt(mul(f,M,lam),m,-1)
            rhs+=mul(f,M,Sft(lam,m)-2*lam+Sft(lam,m,-1))
            rhs+=mul(f-fm,M,lam-Sft(lam,m,-1))
            rhs+=mul((F[r,s]-2*R(F[r,s],m,-1)+R(F[r,s],m,-2))[sl],M,lam)
            rhs+=mul(fm,M,Sft(lam,m,-1,False)-Sft(lam,m,-1))
            if len({r,s,m})==3:
                rhs+=2*mul((R(F[r,s],m)-2*F[r,s]+R(F[r,s],m,-1))[sl],M,lam)
                fs=R(F[r,s],m)-F[r,s]
                b=fs+(R(F[s,m],r)-F[s,m])+(R(F[m,r],s)-F[m,r])
                bsum+=mul(b[sl],M,lam)
                fsum+=mul(fs[sl],M,lam)
                rhs-=2*mul(fs[sl],M,lam)
    assert np.array_equal(bsum,3*fsum)
    assert np.array_equal(lhs,rhs),np.max(np.abs(lhs-rhs))
    print('PASS nonlinear covariant algebra N',N,'all action slopes, current terms, alpha/site',4*N**4)
for N in (2,4):
    for _ in range(2):check(N)
