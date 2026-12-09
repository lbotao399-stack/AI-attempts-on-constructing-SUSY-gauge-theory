#!/usr/bin/env python3
"""Independent R108 replay: source swap coordinates, ternary bijection, finite Laplace budgets."""
from itertools import product,combinations
from collections import Counter
from fractions import Fraction as Q
import math
dirs=range(4); offsets=tuple(product(range(3),repeat=4))
facecols=Counter(); plen=Counter()
def axis(s):return abs(s)-1
for d in dirs:
    hist=Counter()
    for r in offsets:
        stem=[i+1 for i,t in enumerate(r) for _ in range(t)]
        w=stem+[d+1]*3+[-v for v in stem[::-1]]+[-(d+1)]*3
        positions=[]
        while w:
            cancel=next((i for i in range(len(w)-1) if w[i]==-w[i+1]),None)
            if cancel is not None:
                del w[cancel:cancel+2]
                continue
            j=next(i for i in range(len(w)-1) if abs(w[i])>abs(w[i+1]))
            a,b=w[j:j+2]
            low=[w[:j].count(k+1)-w[:j].count(-k-1) for k in dirs]
            low[axis(a)]-=(a<0);low[axis(b)]-=(b<0)
            positions.append((axis(b),axis(a),tuple(k%3 for k in low)))
            w[j:j+2]=[b,a]
        length=len(positions);hist[length]+=1
        for p in positions:facecols[p]+=length
        assert length==3*(sum(r)-r[d])
    assert sum(l*l*n for l,n in hist.items())==99*81
    assert tuple(hist[k] for k in range(0,19,3))==(3,9,18,21,18,9,3)
assert max(facecols.values())==1134
# Reconstruct inverse square map on all fine anchors; includes wrapping different side lengths.
pairs=0
for shape in [(12,)*4,(12,15,12,18)]:
    for k in dirs:
        for x in range(shape[k]):
            for z in range(3):
                q,r=divmod((x-z)%shape[k],3)
                assert (3*q+r+z)%shape[k]==x and 0<=q<shape[k]//3
                pairs+=1
# A small exact arithmetic witness of every energy inequality: noncommuting full S^3 paths
# in the quaternion group Q8, random U assigned on oriented toroidal links; t=0 not divided out.
def mult(q,r):
    i,j=abs(q)-1,abs(r)-1;s=(1 if q>0 else -1)*(1 if r>0 else -1)
    if i==0:return s*(j+1)
    if j==0:return s*(i+1)
    if i==j:return -s
    k=6-i-j
    return s*(k+1)*(1 if (i,j) in ((1,2),(2,3),(3,1)) else -1)
def inv(q):return q if abs(q)==1 else -q
def I(q,r):return 2 if q==-r else int(q!=r)
def shift(x,k,n):return tuple((v+n*(i==k))%12 for i,v in enumerate(x))
import random
rng=random.Random(108)
U={ (x,i): rng.choice([-4,-3,-2,-1,1,2,3,4]) for x in product(range(12),repeat=4) for i in dirs }
def transport(x,w):
    g=1
    for k in w:
        mu=axis(k);y=shift(x,mu,1 if k>0 else -1)
        g=mult(g,U[x,mu] if k>0 else inv(U[y,mu]));x=y
    return g
def prod(qs):
    g=1
    for q in qs:g=mult(g,q)
    return g
def rev(w):return [-v for v in w[::-1]]
def coarse(x,mu,r):
    s=[i+1 for i in dirs for _ in range(r[i])]
    return transport(x,s+[mu+1]*3+rev(s))
def sq(i,j,L):return [i+1]*L+[j+1]*L+[-i-1]*L+[-j-1]*L
n=0
for x in ((0,0,0,0),(9,9,9,9),(0,3,6,9)):
    for i,j in combinations(dirs,2):
        verts=(x,shift(x,i,3),shift(x,j,3),x);axs=(i,j,i,j)
        V=tuple(rng.choice([-4,-3,-2,-1,1,2,3,4]) for _ in range(4))
        trace=lambda P:prod([P[0],P[1],inv(P[2]),inv(P[3])])
        for r in offsets:
            P=tuple(coarse(v,a,r) for v,a in zip(verts,axs))
            y=tuple((v+w)%12 for v,w in zip(x,r));thin=transport(y,sq(i,j,3))
            rootword=[k+1 for k in dirs for _ in range(r[k])]
            g=transport(x,rootword)
            assert trace(P)==prod([g,thin,inv(g)])
            assert I(trace(V),1)<=5*(I(thin,1)+sum(I(p,v) for p,v in zip(P,V)))
            assert I(thin,1)<=9*sum(I(transport(shift(shift(y,i,u),j,v),sq(i,j,1)),1) for u,v in product(range(3),repeat=2))
            n+=1
assert Q(45*9,81)+5*6*Q(max(facecols.values()),81)==425
assert 45*9+5*4*99==2385
rr=0
for _ in range(120):
    B=[Q(rng.randrange(1,1000),rng.randrange(1,20)) for _ in range(10)]
    lamb=Q(7,5);h=Q(1,7)
    lam0=lamb;h0=h;R=2385
    for j,b in enumerate(B,1):
        prev=lamb;lamb=min(b/60,prev/425);h=R*h+60/b
        assert lamb==min([lam0/425**j]+[x/(60*425**(j-1-k)) for k,x in enumerate(B[:j])])
        assert h==R**j*h0+sum(R**(j-1-k)*60/x for k,x in enumerate(B[:j]))
        assert Q(30)*lamb/b<=Q(1,2) and 425*lamb<=prev
        rr+=1
print(f"PASS independent replay: 324 exact source fills, column 1134/81, row 99 on 4 axes; {pairs} periodic factor inverses; {n} noncommuting Q8/common-offset loop witnesses at boundary and interior; {rr} exact recursive budget stages.")
