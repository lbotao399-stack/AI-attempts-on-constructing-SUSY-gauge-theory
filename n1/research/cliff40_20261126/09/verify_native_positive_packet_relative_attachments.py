#!/usr/bin/env python3
"""Exact finite relative-normalization and coverage algebra controls."""
from fractions import Fraction as Q
from itertools import combinations,product
import random
rng=random.Random(73129)
def prod(xs):
    a=Q(1)
    for x in xs:a*=x
    return a
def components(sets):
    rem=set(range(len(sets)));out=[]
    while rem:
        c={rem.pop()}; x=set().union(*(sets[i] for i in c))
        while True:
            hit={i for i in rem if x&sets[i]}
            if not hit:break
            rem-=hit;c|=hit;x|=set().union(*(sets[i] for i in hit))
        out.append(c)
    return out
cnt=0
for _ in range(120):
    sites=list(range(6)); cfg=list(product((0,1),repeat=6))
    # Original independent primitive chart surrogate, arbitrarily tiny
    # positive integrated packet factors, signed optional factors.
    p=[Q(rng.randrange(1,6),10) for _ in sites]
    mu={u:prod(p[i] if v else 1-p[i] for i,v in enumerate(u)) for u in cfg}
    bs=[{0,1},{3,4}]
    def make(x,positive):
        x=sorted(x)
        d={u:Q(rng.randrange(0,5) if positive else rng.randrange(-4,5),100000 if positive else 13) for u in product((0,1),repeat=len(x))}
        if positive and not any(d.values()):d[(0,)*len(x)]=Q(1,100000)
        return lambda u:d[tuple(u[i] for i in x)]
    Ps=[make(b,True) for b in bs]
    es=[set(rng.sample(sites,rng.randrange(1,4))) for j in range(4)]
    fs=[make(e,False) for e in es]
    def E(f):return sum(mu[u]*f(u) for u in cfg)
    wb=[E(f) for f in Ps]
    assert E(lambda u:prod(f(u) for f in Ps))==prod(wb)>0
    for k in range(5):
        for sel in combinations(range(4),k):
            y=[es[e]|set().union(*(b for b in bs if b&es[e])) for e in sel]
            comps=components(y)
            val=E(lambda u:prod(f(u) for f in Ps)*prod(fs[e](u) for e in sel))/prod(wb)
            rhs=Q(1)
            for c in comps:
                ec=[sel[i] for i in c];touch=[j for j,b in enumerate(bs) if any(b&es[e] for e in ec)]
                d=E(lambda u:prod(Ps[j](u) for j in touch)*prod(fs[e](u) for e in ec))/prod(wb[j] for j in touch)
                assert abs(d)<=prod(max(abs(fs[e](u)) for u in cfg) for e in ec)
                rhs*=d
            assert val==rhs;cnt+=1
print("exact positive backbone attachment and primitive factorization",cnt)
cnt=0
for _ in range(500):
    p=[Q(rng.randrange(1,8),1) for j in range(6)];Z=sum(p)
    base=[Q(rng.randrange(0,5),100000) for j in p];base[0]=Q(1,100000)
    wb=sum(a*b for a,b in zip(p,base))/Z
    sup=max(base)
    ev=[rng.randrange(2) for j in p]
    prob=sum(a*e for a,e in zip(p,ev))/Z
    a=Q(rng.randrange(1,6),3)
    f=[Q(rng.randrange(-4,5),4)*a for j in p]
    x=abs(sum(q*b*e*v for q,b,e,v in zip(p,base,ev,f))/Z)
    assert x/wb<=a*min(1,sup*prob/wb)
    assert x<=a*min(wb,sup*prob)
    r=Q(rng.randrange(1,8)+8,8)
    m=[rng.choice([1/r,Q(1),r]) for j in p]
    new=sum(q*b*v for q,b,v in zip(p,base,m))/Z
    assert 1/r<=new/wb<=r and wb/new<=r
    cnt+=1
print("exact real scalar inverse and same joint warning min",cnt)

# actual representative flag assignment for disjoint valid finite cover
# surrogate; includes flag-free optional replacements intersecting b's halo.
cnt=poor=0
for _ in range(500):
    sites=list(range(8)); flags=set(rng.sample(sites,rng.randrange(1,5)))
    # reference partition full site list, discard groups without flags
    def partition():
        bins=[set() for _ in range(4)]
        for i in sites:bins[rng.randrange(4)].add(i)
        return [b for b in bins if b]
    B=[x for x in partition() if x&flags]
    C=[x for x in partition() if (x&flags or rng.randrange(2))]
    # C covers all flags by construction
    inserted=[e for e in C if e not in B]; removed=[b for b in B if b not in C]
    neighbors=[b for b in B if any(b&e for e in inserted)]
    assert removed==neighbors
    rep={j:min(b&flags) for j,b in enumerate(B)}
    owners=[[j for j,b in enumerate(B) if rep[j] in (e&flags)] for e in inserted]
    true=[j for j,b in enumerate(B) if b in removed]
    actual=[j for l in owners for j in l]
    assert sorted(actual)==true
    # signed tiny reference and inserted scalar weights
    wb=[Q(rng.choice([-1,1])*rng.randrange(1,9),1000000) for b in B]
    we=[Q(rng.randrange(-5,6),23) for e in inserted]
    assert prod(we)/prod(wb[j] for j in true)==prod(w/prod(wb[j] for j in own) for w,own in zip(we,owners))
    for e,o in zip(inserted,owners):
        if not e&flags:
            assert not o
            if any(e&b for b in B):poor+=1
    cnt+=1
print("exact representative flag replacement controls",cnt,"flag-free touching examples",poor)
assert poor>0
# Rare shared event can become certain in tilted reference, exact negative.
eps=Q(1,1000000);w=eps; event_after=eps/w
assert event_after==1 and eps<1
print("one negative conditional rarity control")
