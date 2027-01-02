#!/usr/bin/env python3
"""Mixed actual clip-mask diagnostics; finite signed algebra tests are exact."""
from fractions import Fraction as F
from itertools import product, combinations
from random import Random
import math
import numpy as np
rng=Random(20270102)
L=3; N=6;d0=.02
I=np.array([1.,0.,0.,0.])
def mul(q,r):
    a=q[0];b=q[1:];c=r[0];d=r[1:]
    return np.r_[a*c-np.dot(b,d),a*d+c*b+np.cross(b,d)]
def inv(q):return q*np.array([1,-1,-1,-1])
def chord(q,r=I):return np.linalg.norm(q-r)
def randomq():
    a=np.array([rng.gauss(0,1) for _ in range(4)]);return a/np.linalg.norm(a)
def rot(t):
    a=randomq()[1:];a=a/np.linalg.norm(a);return np.r_[math.cos(t),math.sin(t)*a]
def weight(t):
    if t<=1: return 1
    if t>=4: return 0
    a=math.exp(-1/(4-t));b=math.exp(-1/(t-1));return a/(a+b)
def clip(q,u):
    h=mul(q,inv(u));a=weight(chord(h)**2/d0**2)
    if a==0: return u
    theta=math.atan2(np.linalg.norm(h[1:]),h[0])
    if theta==0: return u
    return mul(np.r_[math.cos(a*theta),math.sin(a*theta)*h[1:]/np.linalg.norm(h[1:])],u)
sites=list(product(range(N),repeat=2))
edges=[(x,y) for x in sites for y in [(x[0]+1,x[1]),(x[0],x[1]+1)] if y in sites]
def treepath(x):
    ar,br=(z//L*L for z in x);a,b=x
    return [(ar,br)]+[(i,br) for i in range(ar+1,a+1)]+[(a,j) for j in range(br+1,b+1)]
def tr(g,p):
    q=I
    for x,y in zip(p,p[1:]):
        q=mul(q,g[x,y] if (x,y) in g else inv(g[y,x]))
    return q
def gauge(g,k):
    return {(x,y):mul(mul(k[x],u),inv(k[y])) for (x,y),u in g.items()}
def frames(g):return {x:tr(g,treepath(x)) for x in sites}
plaquettes=[[(x,y),(x+1,y),(x+1,y+1),(x,y+1),(x,y)] for x,y in product(range(N-1),repeat=2)]
roots=[x for x in sites if all(z%L==0 for z in x)]
straight=[[tuple(a+j*(b-a)//L for a,b in zip(x,y)) for j in range(L+1)]
          for x in roots for y in roots if y[0]-x[0]==L and y[1]==x[1] or y[1]-x[1]==L and y[0]==x[0]]
n=0
for _ in range(8):
    raw={e:randomq() for e in edges};repair={e:randomq() for e in edges}
    coarse={}
    rep={}
    for x,y in edges:
        xx=tuple(z//L for z in x); yy=tuple(z//L for z in y)
        if xx==yy:rep[x,y]=I
        else:
            coarse.setdefault((xx,yy),rot(.01))
            rep[x,y]=coarse[xx,yy]
    eta=max(chord(tr(rep,p)) for p in plaquettes)
    rawg=frames(raw);rawtree=gauge(raw,rawg)
    craw={e:clip(rawtree[e],rep[e]) for e in edges}
    masksets=[set(),set(rng.sample(edges,8)),set(rng.sample(edges,8))]
    for mask in masksets+[masksets[1]|masksets[2]]:
        v={e:repair[e] if e in mask else raw[e] for e in edges}
        vg=frames(v);tree=gauge(v,vg);crep={e:clip(tree[e],rep[e]) for e in edges}
        f=gauge(crep,{x:inv(rawg[x]) for x in sites})
        r={x:mul(inv(rawg[x]),vg[x]) for x in sites}
        assert all(chord(crep[e],rep[e])<=2*d0+1e-10 for e in edges)
        assert max(chord(tr(f,p)) for p in plaquettes)<=eta+8*d0+1e-10
        assert all(chord(tr(f,p),tr(rep,p))<=2*L*d0+1e-10 for p in straight)
        for x in sites:
            p=treepath(x)
            if not mask.intersection(zip(p,p[1:])):assert chord(r[x])<1e-10
        if not mask:
            assert all(chord(crep[e],craw[e])<1e-10 for e in edges)
        n+=1

# Exact scalar guard identity, random values including deleted/failed guards.
for _ in range(96):
    d=[rng.choice([F(0), F(1),F(1,2),F(3,5)]) for _ in range(5)]
    q=F(rng.randrange(-9,10),7) # same extended q for every optional subset
    p=F(1)
    for v in d:p*=v
    expansion=F(0)
    for subset in product([False,True],repeat=len(d)):
        a=q
        for v,sel in zip(d,subset):
            if sel:a*=v-1
        expansion+=a
    assert q*p==expansion

# Finite homogeneous truncated completed even bank exponential.
def poly_mul(a,b,D=6):
    out=[F(0)]*(D+1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            if i+j<=D:out[i+j]+=x*y
    return out
def exp_linear(q,D=6):return [q**k/F(math.factorial(k)) for k in range(D+1)]
for _ in range(64):
    labels=[F(rng.randrange(-4,5),7) for _ in range(8)]
    supports=[set(rng.sample(range(9),2)) for _ in labels]
    flag=[set(rng.sample(range(9),3)) for i in range(3)]
    missed=[i for i,S in enumerate(supports) if any(S & G for G in flag)]
    capture=sum((v for i,v in enumerate(labels) if i not in missed),F(0))
    correction=sum((labels[i] for i in missed),F(0))
    assert exp_linear(capture)==poly_mul(exp_linear(sum(labels)),exp_linear(-correction))
# Negative controls: changing extension per deleted guard breaks exact zero;
# counting one missed label twice changes first coefficient.
assert 1 + 2*(0-1) != 0
assert exp_linear(F(0)) != poly_mul(exp_linear(F(2)),exp_linear(F(-4)))
print(f"PASS: {n} mask-frozen SU(2) clipping/cap/route diagnostics; 96 exact guard expansions; 64 exact finite homogeneous missed-bank restorations; 2 negative controls")
