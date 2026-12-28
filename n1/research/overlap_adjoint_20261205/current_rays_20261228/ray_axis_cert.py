"""Exact lower rank from polarized scalar-axis products."""
from itertools import combinations
from functools import lru_cache
from random import Random
import numpy as np
from sys import argv
P=int(argv[1]) if len(argv)>1 else 1009
assert __debug__ and P in (1009,1013) and all(P%i for i in range(2,32))
def configs(x,y,r):
    PS=sorted(((i,j) for i in range(x+1) for j in range(y+1) if i+j),key=lambda t:(sum(t),t))
    def walk(t,x,y,r,v):
        if r==0:
            if x==y==0:yield tuple(v)
            return
        for i in range(t,len(PS)):
            if x+y<sum(map(sum,PS[i:i+r])):break
            a,b=PS[i]
            if x>=a and y>=b:yield from walk(i+1,x-a,y-b,r-1,v+[(a,b)])
    return list(walk(0,x,y,r,[]))
from sys import argv
def det(d):
    count,n,_=d.shape
    t=np.ones(count,dtype=np.int64)
    I=np.arange(count)
    for k in range(n):
        for j in range(k+1,n):
            m=I[d[:,k,k]==0]
            if len(m):
                d[m,k],d[m,j]=d[m,j].copy(),d[m,k].copy()
                t[m]=-t[m]
        t=t*d[:,k,k]%P
        iv=np.array([pow(int(a),P-2,P) for a in d[:,k,k]],dtype=np.int64)
        a=d[:,k,:]*iv[:,None]%P
        d[:,k+1:,:]=(d[:,k+1:,:]-a[:,None,:]*d[:,k+1:,k,None])%P
    return t
def test(x,y,r,want):
    C=configs(x,y,r)
    M=sorted(set(a for v in C for a in v))
    B={m:k for k,m in enumerate(M)}
    V=np.array([[B[m] for m in v] for v in C],dtype=np.int64)
    rng=Random(42)
    rank={}
    for n in range(1,len(C)+9):
        points=[(rng.randrange(1,P),rng.randrange(1,P)) for _ in range(r//2)]
        D=np.array([[e for u,v in points for e in (a*pow(u,a,P)*pow(v,b,P)%P,b*pow(u,a,P)*pow(v,b,P)%P)] for a,b in M],dtype=np.int64)
        col=det(D[V])
        while (w:=np.flatnonzero(col)).size:
            i=int(w[0])
            if i not in rank:
                rank[i]=col*pow(int(col[i]),-1,P)%P
                break
            col=(col-col[i]*rank[i])%P
        if len(rank)==want:break
    print('prime',P,'axis',x,y,r,'monomials',len(C),'samples',n,'rank',len(rank),flush=True)
    assert len(rank)==want
if __name__=='__main__':
    for s in argv[2:] or ['14,14,10,218']:
        test(*map(int,s.split(',')))
