"""Exact finite diagnostics of matching reweight and factorial grouping."""
from fractions import Fraction as F
from itertools import product
from math import factorial
from random import Random
rng=Random(5522)
# one factor for open, one ordered send to a greater slot, one accept;
# actual validity enforces unique accept and sender without collision.
for n in range(1,7):
    h=F(3);u=F(2,7)
    choices=[]
    open_cost=[];pair_cost=[]
    for i in range(n):
        a=F(rng.randrange(1,5),23);open_cost.append(a)
        p={j:F(rng.randrange(1,5),31) for j in range(i+1,n)};pair_cost.append(p)
        choices.append([None,'A']+list(p))
    valid=0
    for d in product(*choices):
        sends=[q for q in d if isinstance(q,int)]
        accepts=[i for i,q in enumerate(d) if q=='A']
        if sorted(sends)!=accepts:continue
        plain=F(1);balanced=F(1)
        for i,q in enumerate(d):
            if q is None:plain*=open_cost[i];balanced*=open_cost[i]
            elif q=='A':balanced*=u
            else:plain*=pair_cost[i][q]/h**2;balanced*=pair_cost[i][q]/(h**2*u)
        assert plain==balanced
        valid+=plain
    row=F(1)
    for a,p in zip(open_cost,pair_cost):row*=a+sum(p.values())/(u*h**2)+u
    assert valid<=row
# multinomial expansion: actual repeated copies carry one original m! divisor.
for _ in range(180):
    ws=[F(rng.randrange(6),7) for j in range(3)]
    m=rng.randrange(8)
    lhs=sum((F(1,factorial(m))*__import__('functools').reduce(lambda a,i:a*ws[i],d,F(1))) for d in product(range(3),repeat=m))
    rhs=sum(ws)**m/factorial(m)
    assert lhs==rhs
print('PASS actual finite valid send/accept reweight rows and 180 repeated-copy multinomial fixtures')
