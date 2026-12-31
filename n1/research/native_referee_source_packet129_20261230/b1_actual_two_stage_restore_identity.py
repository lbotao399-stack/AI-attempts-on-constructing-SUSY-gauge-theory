from fractions import Fraction as F
from math import factorial
from random import Random
from functools import reduce
from operator import mul

rng=Random(851)
# exact Gaussian rational complex pairs, algebra test of actual two-stage log/restore weights.
def cmul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def cscale(z,c):return (z[0]*c,z[1]*c)
def abs2(z):return z[0]**2+z[1]**2
def cprod(L):return reduce(cmul,L,(F(1),F(0)))
def rprod(L):return reduce(mul,L,F(1))
def rc():return (F(rng.randrange(-6,7),rng.randrange(1,6)),F(rng.randrange(-6,7),rng.randrange(1,6)))
passes=0
for _ in range(500):
    seed=iter(range(100)); forced=[]; flags=[]
    # actual final selected exceptional log factors and actual disjoint reserve ledger
    for _ in range(rng.randint(1,4)):
        entries=[(rc(),set(next(seed) for _ in range(rng.randrange(1,4)))) for j in range(rng.randint(1,4))]
        # connected graph on actual numbered entries; all can share anchor
        nf=len(entries); ef=max(0,nf-1)+rng.randrange(0,(nf-1)*(nf-2)//2+1 if nf>1 else 1)
        forced.append((entries,ef)); flags.extend(f for _,f in entries)
    flagUnion=set().union(*flags)
    assert sum(map(len,flags))==len(flagUnion)
    # actual omitted regular labels: meet selected support union once, can repeat with counts.
    corrections=[(rng.randrange(1,4),[(rc(),set()) for _ in range(rng.randint(1,4))]) for _ in range(rng.randint(0,5))]
    logs=list(forced)
    for m,entries in corrections:
        nf=len(entries)
        er=max(0,nf-1)+rng.randrange(0,(nf-1)*(nf-2)//2+1 if nf>1 else 1)
        logs += [(entries,er)]*m
    Xi=rc()
    outer=rprod(F((-1)**m,factorial(m)) for m,_ in corrections)
    direct=cmul(Xi,cscale(cprod(cscale(cprod(a for a,_ in entries),F((-1)**e,factorial(len(entries)))) for entries,e in logs),outer))
    rho=F(rng.randint(1,5))
    lhs=abs2(cscale(direct,rho**len(flagUnion)))
    rhs=abs2(Xi)*outer**2*rprod(F(1,factorial(len(entries))**2) for entries,_ in logs)*rprod(abs2(cscale(a,rho**len(f))) for entries,_ in logs for a,f in entries)
    assert lhs==rhs
    # Arbitrarily large actual support union: no proportionality to seed count assumed
    universe=list(range(rng.randint(5,80)))
    B=[set(rng.sample(universe,rng.randint(0,len(universe)))) for _ in range(rng.randint(1,5))]
    U=set().union(*B)
    C=[set(rng.sample(universe,rng.randint(1,len(universe)))) for _ in range(rng.randint(1,10))]
    a=[F(rng.randrange(8),rng.randint(1,8)) for _ in C]
    H=max([sum(ai for ai,Cr in zip(a,C) if x in Cr) for x in U] or [F(0)])
    omitted=sum(ai for ai,Cr in zip(a,C) if any(Cr&Bf for Bf in B))
    assert omitted <= H*len(U)
    passes+=1
print('PASS',passes,'exact complex-rational two-stage log/restore reserve identities plus true union hit inequalities')
