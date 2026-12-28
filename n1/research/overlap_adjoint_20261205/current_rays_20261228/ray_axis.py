"""Exact lower rank from polarized scalar-axis products."""
from itertools import combinations
from functools import lru_cache
from random import Random
import numpy as np
P=1000003
assert __debug__ and all(P%i for i in range(2,1001))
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
def det(d):
    n=d.shape[0]
    t=1
    for k in range(n):
        R=np.flatnonzero(d[k:,k])
        if not len(R):return 0
        i=R[0]
        if i:
            d[[k,k+i]]=d[[k+i,k]]
            t=-t
        t=t*int(d[k,k])%P
        a=d[k]*pow(int(d[k,k]),-1,P)%P
        d[k+1:]=(d[k+1:]-a*d[k+1:,k,None])%P
    return t
def test(x,y,r):
    C=configs(x,y,r)
    print('xy,r',x,y,r,'axis',len(C),flush=True)
    M=sorted(set(a for v in C for a in v))
    B={m:k for k,m in enumerate(M)}
    V=np.array([[B[m] for m in v] for v in C],dtype=np.int64)
    rng=Random(42)
    rank={}
    for n in range(len(C)+8):
        points=[(rng.randrange(1,P),rng.randrange(1,P)) for _ in range(r//2)]
        def ev(a,b,u,v):
            z=pow(u,a,P)*pow(v,b,P)%P
            return a*z%P,b*z%P
        D=np.array([[e for u,v in points for e in ev(a,b,u,v)] for a,b in M],dtype=np.int64)
        col=np.array([det(t) for t in D[V]],dtype=np.int64)
        while (w:=np.flatnonzero(col)).size:
            i=int(w[0])
            if i not in rank:
                rank[i]=col*pow(int(col[i]),-1,P)%P
                break
            col=(col-col[i]*rank[i])%P
    print('products lower',len(rank),flush=True)
if __name__=='__main__':
    for x in range(14,20):test(x,28-x,10)
