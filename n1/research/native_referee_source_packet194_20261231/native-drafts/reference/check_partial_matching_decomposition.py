#!/usr/bin/env python3
"""Exact free ordered Wick-to-open partial matching decomposition.

Arbitrary rational internal same-half covariance (not assumed PSD).
Reflected internal covariance is reverse-transpose conjugated; cross
pair is an actual rational finite-mode Gram. Enumerates Wick complete
vs partial internal + all cross bijections, with odd Koszul signs.
Independent combinatorial test, not continuum or native Lean closure.
"""
from fractions import Fraction as F
from itertools import permutations
from random import Random
rng=Random(2220)

def wick(L,C):
    if not L:return F(1)
    a,*tail=L
    z=F(0)
    for j,b in enumerate(tail):
        if a[1]!=b[1]:continue
        sg=(-1)**sum(v[1] for v in tail[:j]) if a[1] else 1
        z+=sg*C[a[0],b[0]]*wick(tail[:j]+tail[j+1:],C)
    return z

def partial(L,C):
    if not L:return [(F(1),())]
    a,*tail=L
    z=[(c,(a,)+o) for c,o in partial(tail,C)]
    for j,b in enumerate(tail):
        if a[1]!=b[1]:continue
        sg=(-1)**sum(v[1] for v in tail[:j]) if a[1] else 1
        z.extend((sg*C[a[0],b[0]]*c,o) for c,o in partial(tail[:j]+tail[j+1:],C))
    return z

def perm_sign(perm):
    return (-1)**sum(a>b for i,a in enumerate(perm) for b in perm[i+1:])

def cross(L,R,C):
    out=F(1)
    for odd in (False, True):
        l=[a for a,o in L if o==odd]
        r=[a for a,o in R if o==odd]
        if len(l)!=len(r):return F(0)
        n=len(l)
        z=F(0)
        for perm in permutations(range(n)):
            c=F(perm_sign(perm) if odd else 1)
            for i,j in enumerate(perm):c*=C[l[i],r[j]]
            z+=c
        out*=z
    return out

def run(n,m):
    l=[(('l',i),bool(rng.randrange(2))) for i in range(n)]
    r=[(('r',i),bool(rng.randrange(2))) for i in range(m)]
    C={}
    for half in (l,r):
        for i,(a,o) in enumerate(half):
            for b,o2 in half[i+1:]:
                # same-slot omitted, but otherwise arbitrary rational.
                c=F(rng.randrange(-4,5),rng.randrange(1,5)) if o==o2 and rng.randrange(3) else F(0)
                C[a,b]=c
    lr=dict(C)
    for i,(a,o) in enumerate(l):
        for b,o2 in l[i+1:]:
            lr[b,a]=C[a,b]  # real reflected reverse of inside covariance
    modes={a:[F(rng.randrange(-3,4),rng.randrange(1,4)) for _ in range(3)] for a,_ in l+r}
    for a,o in l:
        for b,o2 in r:
            C[a,b]=lr[a,b]=sum(u*v for u,v in zip(modes[a],modes[b])) if o==o2 else F(0)
    full=wick(list(reversed(l))+r,lr)
    dec=sum(c*d*cross(o,p,C) for c,o in partial(l,C) for d,p in partial(r,C))
    assert full==dec,(n,m,l,r,full,dec)

count=0
for n in range(7):
    for m in range(7):
        for _ in range(20):
            run(n,m);count+=1
print(f"PASS {count} exact mixed Wick entries, arbitrary same-half kernels and finite positive cross Gram; partial internal coefficients and odd inversion signs.")
