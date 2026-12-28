"""Exact checks of the small exterior witnesses and the positive-index Hamiltonian minimum.
No packages required. All matrix entries are integers, and elimination is over Q.
"""
from itertools import combinations
from functools import lru_cache
from fractions import Fraction
assert __debug__


def key(A):
    return sum(A),A[0]


def indices(n):
    return [(a,d-a) for d in range(1,n+1) for a in range(d+1)]


def add(U,V):
    return U[0]+V[0],U[1]+V[1]


def det(U,V):
    return U[0]*V[1]-U[1]*V[0]


def product(P,Q):
    Z={}
    for K,a in P.items():
        for L,b in Q.items():
            if any(x in K for x in L):continue
            sign=(-1)**sum(key(u)>key(v) for u in K for v in L)
            M=tuple(sorted(K+L,key=key))
            Z[M]=Z.get(M,0)+a*b*sign
    return {K:a for K,a in Z.items() if a}


@lru_cache(None)
def S(A):
    target=add(A,(1,1))
    return {(U,V):det(U,V) for U,V in combinations(indices(sum(A)+1),2)
            if add(U,V)==target and det(U,V)}


def witness(A,B,H):
    first=product(S(A),{(B,):1})
    second=product({(A,):1},S(B))
    for M in H:
        first=product(first,S(M))
        second=product(second,S(M))
    return first,second


def basis(r,j):
    if r==0:return [()] if j==0 else []
    if j<0:return []
    L=indices(j)
    prefix=[0]
    for A in L:prefix.append(prefix[-1]+sum(A))
    def walk(k,r,j):
        if not r:
            if not j:yield ()
            return
        for i in range(k,len(L)+1-r):
            if prefix[i+r]-prefix[i]>j:break
            for U in walk(i+1,r-1,j-sum(L[i])):yield (L[i],)+U
    return list(walk(0,r,j))


def diff(K):
    Z={}
    for k,A in enumerate(K):
        T=product({K[:k]+K[k+1:]:1},S(A))
        for M,y in T.items():Z[M]=Z.get(M,0)+(-1)**k*y
    return {M:y for M,y in Z.items() if y}


def rank(columns):
    piv={}
    for X in columns:
        U={K:Fraction(y) for K,y in X.items()}
        while U:
            L=max(U)
            t=U[L]
            if L not in piv:
                piv[L]={K:y/t for K,y in U.items()}
                break
            for K,y in piv[L].items():
                z=U.get(K,0)-t*y
                if z:U[K]=z
                else:U.pop(K,None)
    return len(piv)


def check(r):
    cost=sum(map(sum,indices(r)[:r]))
    A,B,C=(basis(r+i,cost+2*i) for i in [-1,0,1])
    X,Y=[[diff(K) for K in U] for U in [A,B]]
    assert all(set(col)<=set(B) for col in X)
    assert all(set(col)<=set(C) for col in Y)
    D=dict(zip(B,Y))
    for col in X:
        z={}
        for K,a in col.items():
            for L,b in D[K].items():z[L]=z.get(L,0)+a*b
        assert not any(z.values())
    m,n=rank(X),rank(Y)
    rem=len(B)-m-n
    assert rem==int(r in [2,5,7])
    print(r,cost,len(A),len(B),len(C),m,n,rem)


if __name__=='__main__':
    print('r cost before minimum after incoming outgoing cohomology')
    for r in range(1,10):check(r)
    p=tuple(indices(2))
    a=p+((0,3),(3,0))
    b=p+((1,2),(2,1))
    X,Y=witness((0,1),(0,2),((1,1),(3,0)))
    assert X=={b:-4} and Y=={a:36,b:8}
    print('seven',X.get(a,0)-Y[a],X[b]-Y[b])
    base=tuple(indices(3))
    X,Y=witness((1,0),(2,0),((2,0),(1,2),(0,4)))
    assert X=={base:36} and Y=={base:-144}
    print('nine',X[base],Y[base],X[base]-Y[base])
    print('PASS')
