"""Exact rational controls for local-column support, defect, and nested fees.
Finite fixtures, not physical gauge simulation or uniform analytic proof."""
from fractions import Fraction as F
from itertools import combinations
from random import Random
from functools import lru_cache
import sympy as sp
rng=Random(13804)

def dist(i,j,n): return min((i-j)%n,(j-i)%n)
def ball(j,R,n): return frozenset(i for i in range(n) if dist(i,j,n)<=R)
def diameter(Y,n): return max(dist(i,j,n) for i in Y for j in Y)
@lru_cache(None)
def cover(Y,B,n):
    balls=[ball(j,B,n) for j in range(n)]
    for k in range(1,n+1):
        for cc in combinations(range(n),k):
            U=frozenset().union(*(balls[j] for j in cc))
            if not Y<=U: continue
            V={min(U)}
            while True:
                x=V|{i for i in U if any(dist(i,j,n)<=1 for j in V)}
                if x==V:break
                V=x
            if V==set(U): return k
    raise ValueError

def collect(labels,n):
    M=sp.zeros(n)
    for i,j,Y,x in labels:
        M[i,j]+=sp.Rational(x.numerator,x.denominator)
    return M

def params(labels,R,N,n):
    short=[e for e in labels if diameter(e[2],n)<=R]
    long=[e for e in labels if diameter(e[2],n)>R]
    M=collect(labels,n);S=collect(short,n);T=collect(long,n)
    assert M==S+T
    X=sp.zeros(n)
    for j in range(n):
        W=sorted(ball(j,N,n)); V=ball(j,N+R,n)
        p=W.index(j)
        for i,k,Y,_ in short:
            if i in W and k in W: assert Y<=V
        inv=S.extract(W,W).inv()
        for i,u in enumerate(W):X[u,j]=inv[i,p]
    es=S*X-sp.eye(n);e=M*X-sp.eye(n)
    assert e==es+T*X
    for j in range(n):
        W=ball(j,N,n);V=ball(j,N+R,n)
        for i in range(n):
            if i in W:assert es[i,j]==0
            else:
                assert es[i,j]==(S*X)[i,j]
                for u,k,Y,v in short:
                    if u==i and k in W and X[k,j]!=0:
                        assert Y<=V and i in V
    assert X-M.inv()==M.inv()*e
    return M,S,T,X,es,e

def weighted(A,B,n):
    # Rational proxies exp(zeta)=3/2, exp(beta)=5/4, exp(sigma')=9/8.
    rows=[F(0)]*n;cols=rows.copy();hits=rows.copy()
    for i,j,Y,x in A:
        m=abs(x)*F(3,2)**cover(Y,B,n)*F(5,4)**dist(i,j,n)*F(9,8)**diameter(Y,n)
        rows[i]+=m;cols[j]+=m
        for o in Y:hits[o]+=m
    return max(rows+cols),max(hits)

def product(A,B):
    return [(i,l,Y|V,x*y) for i,j,Y,x in A for k,l,V,y in B if j==k and x*y]
def mlabels(M,N,R):
    n=M.rows
    return [(i,j,ball(j,N+R,n),F(M[i,j])) for i in range(n) for j in range(n) if M[i,j]]

windows=0;nested=0;remote=0;geos=0
for f in range(28):
    n=9; labels=[]
    for i in range(n):
        labels.append((i,i,frozenset((i,)),F(4)))
        j=(i+1)%n;v=F(rng.randrange(1,5),40)
        labels.append((i,j,frozenset((i,j)),v))
        labels.append((j,i,frozenset((i,j)),-v/2)) # nonnormal
        # genuine long determining read at a diagonal endpoint.
        y=(i+4)%n
        labels.append((i,i,frozenset((i,y)),F(rng.randrange(1,6),100)))
    prior=None; pieces=[]
    for N in (2,3,4):
        R=N//2
        M,S,T,X,es,e=params(labels,R,N,n)
        assert M!=M.T
        # strict small exact Euclidean accretivity follows diagonally dominant
        # symmetric part; fixture only exercises algebra.
        assert all(S[i,i]>sum(abs((S[i,j]+S[j,i])/2) for j in range(n) if i!=j) for i in range(n))
        if prior is None: pieces.append(X)
        else:
            pieces.append(X-prior)
            assert sum(pieces,sp.zeros(n))==X
            nested+=1
        prior=X
        # Finite exact geometric sum and remainder, no convergence inference.
        partial=sum(((-e)**k for k in range(4)),sp.zeros(n))
        assert M*X*partial==sp.eye(n)-(-e)**4
        assert M.inv()-X*partial==M.inv()*((-e)**4)
        windows+=1
    # Actual endpoint-only truncation sees remote diagonal coefficient;
    # diameter-short truncation correctly does not.
    changed=labels.copy()
    i,j,Y,x=changed[3]; assert i==j and diameter(Y,n)==4
    changed[3]=(i,j,Y,x+F(2,3))
    _,S0,_,X0,_,_=params(labels,1,2,n)
    _,S1,_,X1,_,_=params(changed,1,2,n)
    assert S0==S1 and X0==X1 and collect(labels,n)!=collect(changed,n)
    remote+=1

for _ in range(200):
    n=8;B=rng.randrange(1,3)
    def random_labels():
        A=[]
        for i in range(n):
            for j in range(n):
                if rng.randrange(3): continue
                Y=frozenset((i,j,rng.randrange(n)))
                A.append((i,j,Y,F(rng.randrange(-4,5),19)))
        return A
    A=random_labels();X=random_labels();P=product(A,X)
    a,h=weighted(A,B,n);b,k=weighted(X,B,n);c,l=weighted(P,B,n)
    assert c<=a*b and l<=h*b+a*k
    for i,j,Y,x in A:
        for k,l,V,y in X:
            if j==k:
                assert Y&V
                assert cover(Y|V,B,n)<=cover(Y,B,n)+cover(V,B,n)
                assert diameter(Y|V,n)<=diameter(Y,n)+diameter(V,n)
                assert dist(i,l,n)<=dist(i,j,n)+dist(j,l,n)
                geos+=1

print('Exact principal windows/finite Dyson remainder:',windows)
print('Exact nested differences / remote diagonal negative controls:',nested,remote)
print('Exact native product Hit/row checks and linked geometry:',200,geos)
