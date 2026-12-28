"""Cone transitions and all possible incoming harmonic configurations."""
from itertools import combinations
from functools import lru_cache
from math import gcd
from sys import argv
assert __debug__
def tri(n):return n*(n+1)//2
def order(P):
    a,b=P
    return b/(a+b)
def det(P,Q):return P[0]*Q[1]-P[1]*Q[0]
def configs(x,y,r):
    PS=sorted(((i,j) for i in range(x+1) for j in range(y+1) if gcd(i,j)==1),key=lambda t:(sum(t),order(t)))
    @lru_cache(None)
    def cost(i,r):
        return sum(sorted((sum(p)*j for p in PS[i:i+r] for j in range(1,r+1)))[:r]) if len(PS)>i else 9999999
    def walk(t,x,y,r,v):
        if r==0:
            if x==y==0:yield tuple(sorted(v,key=lambda u:order(u[0])))
            return
        for i in range(t,len(PS)):
            if x+y<cost(i,r):break
            a,b=PS[i]
            for p in range(1,r+1):
                m,n=x-a*tri(p),y-b*tri(p)
                if min(m,n)<0:break
                yield from walk(i+1,m,n,r-p,v+[(PS[i],p)])
    return list(walk(0,x,y,r,[]))
def majorizes(src,dst):
    for R in set(dict(src))|set(dict(dst)):
        t=sum(tri(p)*abs(det(P,R)) for P,p in src)-sum(tri(p)*abs(det(P,R)) for P,p in dst)
        if t<0:return False
    return True
def edges(v):
    for i,j in combinations(range(len(v)),2):
        P,p=v[i]
        Q,q=v[j]
        C=P[0]*p+Q[0]*q,P[1]*p+Q[1]*q
        if min(p,q)>1 or abs(det(P,Q))!=1 or C in dict(v):continue
        w=dict(v)
        w[P]-=1
        w[Q]-=1
        w[C]=1
        yield i,j,tuple(sorted(((a,b) for a,b in w.items() if b),key=lambda t:order(t[0])))
def names(v):
    return ' '.join(f'{i}{j}'+(f'^{p}' if p>1 else '') for (i,j),p in v)

from random import Random
import numpy as np
P=1000003
assert __debug__ and all(P%i for i in range(2,1001))
def invariants(s):
    n=len(s)
    def rec(i,stack,hist):
        if i==n:
            if not stack:yield tuple(hist)
            return
        for l in range(min(len(stack),2*s[i])+1):
            if len(stack)+2*s[i]-2*l>2*sum(s[i+1:]):continue
            yield from rec(i+1,stack[:len(stack)-l]+(i,)*(2*s[i]-l),hist+[(k,i) for k in stack[len(stack)-l:]])
    return list(rec(0,(),[]))
def reduce(mat):
    mat=mat%P
    row=0
    for col in range(mat.shape[1]):
        idx=np.flatnonzero(mat[row:,col])
        if not len(idx):continue
        if idx[0]:mat[[row,row+idx[0]]]=mat[[row+idx[0],row]]
        mat[row]=mat[row]*pow(int(mat[row,col]),-1,P)%P
        t=mat[:,col].copy()
        t[row]=0
        mat=(mat-t[:,None]*mat[row])%P
        row+=1
        if row==mat.shape[0]:break
    return row
def proj(s,M,i,j,count,seed):
    rng=Random(seed)
    Y=np.array([rng.sample(range(P),len(s)) for _ in range(count)],dtype=np.int64).T
    Y[j]=Y[i]
    W=(Y[None,:,:]-Y[:,None,:])%P
    W[i,j]=W[j,i]=1
    X=np.array([[pow(int(f),-1,P) if f else 0 for f in arr] for arr in W[:,i]])
    out=[]
    for t,T in enumerate(M):
        m=sum({a,b}=={i,j} for a,b in T)
        if m>1:
            out.append(np.zeros(count,dtype=np.int64))
            continue
        y=1
        for a,b in T:y=y*W[a,b]%P
        if m:w=(2*s[i]+2*s[j])*(1 if i<j else -1)
        else:
            w=0
            for a,b in T:
                for k,l in [(a,b),(b,a)]:
                    if k==i:w=w-2*s[j]*X[l]
                    if k==j:w=w+2*s[i]*X[l]
        out.append(y*(w%P)%P)
    return np.array(out).T
def test(s,pairs):
    B=invariants(s)
    if not B:return 0,0
    n=len(B)
    rows=[]
    for k,(i,j) in enumerate(pairs):
        S=tuple(l for t,l in enumerate(s) if t not in (i,j))+(s[i]+s[j]-1,)
        m=len(invariants(S))
        if m:rows.append(proj(s,B,i,j,m+4,72+k))
    return n,n-reduce(np.concatenate(rows,axis=0)) if rows else n
def states(n):
    t=[]
    for i in range(2*n-23):
        for j in range(2*n-23-i):
            for v in configs(n-i,n-j,10):
                t.append(((i,j),v))
    return t

def ray_weights(c):
    B,v=c
    def I(R):
        return sum(tri(s)*abs(det(R,L)) for L,s in v)+abs(det(R,B))
    return [I((a,b)) for a in range(9) for b in range(9) if gcd(a,b)==1]
@lru_cache(None)
def dom(c,d):
    if any(i>j for i,j in zip(c[0],d[0])):return False
    return all(x>=y for x,y in zip(ray_weights(c),ray_weights(d)))
def arrows(c):
    B,v=c
    for i,j,w in edges(v):
        if j==i+1:yield (i,j),(B,w)
    for i,(R,s) in enumerate(v):
        if det(R,B)==0:
            D=B[0]+R[0]*s,B[1]+R[1]*s
            w=v[:i]+(((R,s-1),) if s>1 else ())+v[i+1:]
            yield (i,len(v)),(D,w)

def inspect(n=13):
    S=states(n)
    assert n==13 and len(S)==32
    terms={}
    for k,c in enumerate(S):
        B,v=c
        s=tuple(p for R,p in v)+(1,)
        terms[k]=s,[(edge,{i for i,a in enumerate(S) if i!=k and dom(a,row)}) for edge,row in arrows(c)]
        print('column',k,B,names(v),len(invariants(s)))
    print('total',sum(len(invariants(s)) for s,_ in terms.values()),flush=True)
    remaining=set(terms)
    def private(k):
        return [p for p,neighbors in terms[k][1] if not(neighbors & remaining)]
    def sweep():
        for t in range(len(S)):
            old=len(remaining)
            for k in sorted(remaining,reverse=True):
                pairs=private(k)
                d,a=test(terms[k][0],pairs)
                if a==0:
                    print('remove',k,'dimension',d,'tests',pairs,flush=True)
                    remaining.remove(k)
            if len(remaining)==old:break
    def block(axis,outside,special,x,y,required):
        # Preserve a pure axis of maximal current energy. The next ray
        # outside the diagonal cone, when present, must also be preserved.
        allow=[]
        for k in sorted(remaining):
            B,v=S[k]
            if B!=(0,0):continue
            D=dict(v)
            assert D.get(axis,0)<=dict(S[special][1])[axis]
            if D.get(axis,0)!=dict(S[special][1])[axis]:continue
            del D[axis]
            def side(p):return p[0] if axis==(1,0) else p[1]
            def deep(p):return sum(p)-side(p)
            if outside:
                assert all(side(p)*deep(outside)<=deep(p)*side(outside) for p in D)
                if outside not in D:continue
                assert D.pop(outside)==1
            assert all(side(p)<=deep(p) for p in D)
            assert sum(D.values())==6
            assert sum((deep(p)-side(p))*tri(s) for p,s in D.items())==x
            assert sum(side(p)*tri(s) for p,s in D.items())==y
            allow.append(k)
        print('block',axis,outside,x,y,'columns',allow,'needed',special,'private',private(special),flush=True)
        assert special in allow and set(required)<=set(private(special))
        return allow
    sweep()
    assert 16 not in remaining
    assert block((0,1),None,15,10,3,[(2,3)])==[13,15]
    remaining.remove(15)
    sweep()
    for axis,outside,cols in [((0,1),(1,3),[6,11]),((1,0),(3,1),[7,11])]:
        assert block(axis,outside,11,8,4,[(0,1),(3,4)])==cols
    remaining.remove(11)
    sweep()
    assert block((1,0),(2,1),9,7,5,[(0,1),(0,5)])==[3,4,9]
    assert block((0,1),(1,2),10,7,5,[(3,4),(4,5)])==[1,2,10]
    remaining.remove(9)
    remaining.remove(10)
    sweep()
    assert not remaining
    print('PASS conditional on the three local odd-spin tests',flush=True)
if __name__=='__main__':inspect()
