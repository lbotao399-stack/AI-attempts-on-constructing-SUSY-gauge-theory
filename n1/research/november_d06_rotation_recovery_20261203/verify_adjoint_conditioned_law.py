#!/usr/bin/env python3
"""Exact cubical F2 cochain and constant-fiber Haar weight controls.
Does NOT establish a Gibbs mixing/continuum theorem."""
from fractions import Fraction as F
from itertools import product,combinations
from random import Random

def gf2_rank(rows):
    piv={}
    for r in rows:
        while r:
            k=r.bit_length()-1
            if k in piv: r^=piv[k]
            else: piv[k]=r; break
    return len(piv)
def xor(items):
    out=0
    for i in items: out^=1<<i
    return out
cnt=0
for N in (2,3,4):
    sites=list(product(range(N),repeat=4)); V=len(sites)
    axes=range(4); pairs=list(combinations(axes,2))
    edges=[(x,i) for x in sites for i in axes]
    faces=[(x,i,j) for x in sites for i,j in pairs]
    ei={e:i for i,e in enumerate(edges)}
    pi={p:i for i,p in enumerate(faces)}
    def move(x,i):
        a=list(x); a[i]=(a[i]+1)%N; return tuple(a)
    rows_d1=[xor(ei[e] for e in ((x,i),(move(x,i),j),(move(x,j),i),(x,j))) for x,i,j in faces]
    rows_d2=[]
    for x in sites:
        for dirs in combinations(axes,3):
            ids=[]
            for k in dirs:
                i,j=[l for l in dirs if l!=k]
                ids.extend((pi[(x,i,j)],pi[(move(x,k),i,j)]))
            rows_d2.append(xor(ids))
    periods=[xor(pi[(x,i,j)] for x in sites if all(x[k]==0 for k in axes if k not in (i,j))) for i,j in pairs]
    # Every coboundary is closed and has zero periods.
    for row in rows_d2+periods:
        r=0
        for i in range(len(faces)):
            if row>>i&1: r^=rows_d1[i]
        assert r==0
        cnt+=1
    rank1=gf2_rank(rows_d1)
    assert rank1==3*V-3
    assert len(edges)-rank1==V+3 # kernel d_1 = vertex gauges + 4 twists
    assert len(faces)-gf2_rank(rows_d2)==rank1+6
    assert len(faces)-gf2_rank(rows_d2+periods)==rank1
    cnt+=4
# A finite quotient fiber analogy with exact rational weights.
# Every good fiber is one coset of ker(d), all other points discarded.
rng=Random(104)
for bits in range(3,8):
    k=1<<bits; D=4
    allz=range(k)
    def d(z):return z>>2
    for _ in range(20):
        # each adjoint Y either has no good class or exactly one
        good=[rng.choice([None]+list(range(k//D))) for _ in range(5)]
        if all(g is None for g in good):continue
        weights=[F(rng.randrange(1,100),rng.randrange(1,100)) for _ in good]
        masses=[sum((weights[y]/k for z in allz if d(z)==g),F(0))
                if g is not None else F(0) for y,g in enumerate(good)]
        target=[weights[y] if g is not None else F(0) for y,g in enumerate(good)]
        assert all(m==F(D,k)*t for m,t in zip(masses,target))
        assert [m/sum(masses) for m in masses]==[t/sum(target) for t in target]
        cnt+=2
print(f"PASS {cnt} exact cubical cochain and constrained fiber-normalization controls")
