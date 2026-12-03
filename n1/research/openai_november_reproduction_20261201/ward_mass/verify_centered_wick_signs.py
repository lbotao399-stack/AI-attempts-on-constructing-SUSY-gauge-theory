#!/usr/bin/env python3
"""Finite-field checks of the shifted local Wick symbol and ordered bridge sign."""
from functools import lru_cache
import random

P=65537
def add(A,B):
    C=dict(A)
    for m,a in B.items(): C[m]=(C.get(m,0)+a)%P
    return {m:a for m,a in C.items() if a}
def scale(A,a): return {m:b*a%P for m,b in A.items() if b*a%P}
def mul(A,B):
    C={}
    for m,a in A.items():
        for n,b in B.items():
            if m&n: continue
            q=m; inv=0
            while q:
                t=q&-q; inv+=(n&(t-1)).bit_count(); q-=t
            k=m|n
            C[k]=(C.get(k,0)+(-1 if inv&1 else 1)*a*b)%P
    return {m:a for m,a in C.items() if a}
def exp(A,r):
    T=E={0:1}
    for k in range(1,r+1):
        T=scale(mul(T,A),pow(k,-1,P))
        E=add(E,T)
    return E
def wick(A,G):
    n=len(G); mask=(1<<n)-1
    @lru_cache(None)
    def pf(m):
        if not m: return 1
        if m.bit_count()%2: return 0
        i=(m&-m).bit_length()-1
        z=m^(1<<i); k=z; val=0; s=1
        while k:
            t=k&-k; j=t.bit_length()-1
            val+=s*G[i][j]*pf(z^t)
            s=-s; k-=t
        return val%P
    C={}
    for m,a in A.items():
        u=m>>n
        C[u]=(C.get(u,0)+a*pf(m&mask))%P
    return {m:a for m,a in C.items() if a}
def lform(c,v):
    A={}
    for x,y in zip(c,v): A=add(A,scale(y,x))
    return A
def quad(M,v):
    A={}
    for i,row in enumerate(M):
        for j in range(i+1,len(v)): A=add(A,scale(mul(v[i],v[j]),row[j]))
    return A
def skew(n,R):
    A=[[0]*n for _ in range(n)]
    for i in range(n):
        for j in range(i+1,n):
            A[i][j]=R.randrange(-11,12);A[j][i]=-A[i][j]
    return A
def mm(A,B):
    return [[sum(a*b for a,b in zip(r,c))%P for c in zip(*B)] for r in A]
def inverse(A):
    n=len(A); T=[r+[int(i==k) for k in range(n)] for i,r in enumerate(A)]
    for i in range(n):
        j=next((j for j in range(i,n) if T[j][i]),None)
        if j is None: return None
        T[i],T[j]=T[j],T[i]
        a=pow(T[i][i],-1,P);T[i]=[x*a%P for x in T[i]]
        for j in range(n):
            if j!=i:
                b=T[j][i];T[j]=[(x-b*y)%P for x,y in zip(T[j],T[i])]
    return [r[n:] for r in T]

def check_local(n,R):
    G,V=skew(n,R),skew(n,R)
    VG=mm(V,G);m=[[(int(i==j)-VG[i][j])%P for j in range(n)] for i in range(n)]
    z=inverse(m)
    if z is None: return False
    X=mm(z,V);GX=mm(G,X)
    ell=[R.randrange(1,21) for _ in range(n)];u=mm([ell],[[int(i==j)+GX[i][j] for j in range(n)] for i in range(n)])[0]
    eta=[{1<<i:1} for i in range(n)]
    shifted=[{1<<i:1,1<<(n+i):1} for i in range(n)]
    e=exp(quad(V,shifted),n//2)
    W=wick(e,G); w=W[0]
    U=scale(exp(quad(X,eta),n//2),w)
    assert W==U
    actual=wick(mul(lform(ell,shifted),e),G)
    assert actual==mul(lform(u,eta),U)
    return True
def derivative(A,i):
    C={}
    for m,a in A.items():
        if m&(1<<i): C[m^(1<<i)]=a*(-1 if (m&((1<<i)-1)).bit_count()%2 else 1)%P
    return C
def check_bridge(n,R):
    # Local Wick symbols for arbitrary (not only Gaussian) marked polynomials.
    # The two odd marks appear in native A-then-B order.
    GA,GB=skew(n,R),skew(n,R)
    J=[[R.randrange(-9,10) for _ in range(n)] for _ in range(n)]
    G=[GA[i]+J[i] for i in range(n)]+[[-J[i][j] for i in range(n)]+GB[j] for j in range(n)]
    f=lambda:{m:R.randrange(1,51) for m in range(1<<n) if m.bit_count()%2}
    A,B=f(),f();live=mul(A,{m<<n:a for m,a in B.items()})
    target=wick(live,G).get(0,0)
    def shifted(A,H):
        Z={}
        for m,a in A.items():
            q={0:a}
            for i in range(n):
                if m&(1<<i):q=mul(q,{1<<i:1,1<<(i+n):1})
            Z=add(Z,q)
        return wick(Z,H)
    local=mul(shifted(A,GA),{m<<n:a for m,a in shifted(B,GB).items()})
    def cross(S):
        D={}
        for i in range(n):
            Ai=derivative(S,i)
            for j in range(n):
                D=add(D,scale(derivative(Ai,n+j),J[i][j]))
        return D
    step=local;whole=local.get(0,0)
    for k in range(1,n+1):
        step=scale(cross(step),pow(k,-1,P));whole=(whole+step.get(0,0))%P
    assert whole==target

rng=random.Random(483603)
ncase=0
for n,loops in [(2,24),(4,24),(6,12)]:
    for _ in range(loops):ncase+=check_local(n,rng)
for n in (2,4,6):
    for _ in range(8):check_bridge(n,rng)
print(f"{ncase} shifted local (vacuum and one-pin) checks, 24 ordered bridge checks")
