"""Exact representative weighted union and actual periodic plaquette incidence."""
from fractions import Fraction as Q
from random import Random
from itertools import product,combinations
rng=Random(202701021)
for n in (3,4,5):
    sites=list(product(range(n),repeat=4))
    def shift(x,i):return tuple((z+(k==i))%n for k,z in enumerate(x))
    incident={}
    for x in sites:
        for i,j in combinations(range(4),2):
            f=(x,i,j)
            for e in [(x,i),(shift(x,i),j),(shift(x,j),i),(x,j)]:
                incident.setdefault(e,set()).add(f)
    assert all(len(S)==6 for S in incident.values())
    for _ in range(40):
        faces=rng.sample(list(product(sites,list(combinations(range(4),2)))),min(15,len(sites)))
        picks=[]
        for x,(i,j) in faces:
            picks.append(rng.choice([(x,i),(shift(x,i),j),(shift(x,j),i),(x,j)]))
        assert len(picks)<=6*len(set(picks))
print('PASS exact physical 4D periodic face→stored-link incidence and 120 witness assignments')
for _ in range(500):
    n=rng.randrange(1,9);sets=[]
    for fam in range(4):
        S={i:Q(rng.randrange(1,30 if fam==3 else 10)) for i in range(n) if rng.randrange(2)}
        sets.append(S)
    p,l,o,bad=sets
    oth={i:max(o.get(i,0),bad.get(i,0)) for i in set(o)|set(bad)}
    union={i:max(s.get(i,0) for s in sets) for i in set().union(*(set(s) for s in sets))}
    U=sum(v*v for v in union.values())
    P,L,O,B=[sum(v*v for v in s.values()) for s in (p,l,o,bad)]
    assert U>=Q(1,3)*(P+L+sum(v*v for v in oth.values()))
    assert U>=Q(1,3)*(P+L+Q(1,2)*(O+B))
    # If bad mean cost ≤half assigned bad threshold budget, positive reserve left.
    mean_cost=Q(1,12)*B
    assert U-mean_cost>=Q(1,3)*(P+L)+Q(1,6)*O+Q(1,12)*B
print('PASS 500 exact squared-threshold-weighted union/split and source bad mean reserve tests')
for kmax in range(1,13):
    p=Q(1,1000)
    from math import comb
    lhs=sum(Q(comb(kmax,k))*4**k*p**k for k in range(kmax+1))
    assert lhs==(1+4*p)**kmax
print('PASS 12 exact source-face good/bad subset sums')
