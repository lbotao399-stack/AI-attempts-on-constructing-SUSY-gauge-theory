"""Exact finite telescope, group ownership and summed optional bounds."""
from fractions import Fraction as Q
from random import Random
from itertools import product
rng=Random(277)
def prodq(v):
    z=Q(1)
    for x in v:z*=x
    return z
for _ in range(200):
    n=rng.randrange(1,8)
    chi=[Q(rng.randrange(11),10) for j in range(n)]
    # Correct original h zero receipt: if product chi nonzero h must vanish.
    h=Q(rng.randrange(-6,7),5) if prodq(chi)==0 else Q(0)
    tel=sum(h*prodq(chi[:j])*(1-chi[j]) for j in range(n))
    assert h==tel
    assert 1-prodq(chi)==sum(prodq(chi[:j])*(1-chi[j]) for j in range(n))
for _ in range(150):
    n=rng.randrange(1,7);m=rng.randrange(1,5)
    rep=[rng.randrange(m) for j in range(n)]
    a=[Q(rng.randrange(1,10),10) for j in range(n)]
    rare=Q(1,17)
    total=Q(0)
    for bits in product((0,1),repeat=n):
        J=[j for j,b in enumerate(bits) if b]
        T={rep[j] for j in J}
        total+=prodq(a[j] for j in J)*rare**len(T)
    # Product over groups charges one rare weight per distinct representative.
    bound=prodq(1+rare*(prodq(1+a[j] for j in range(n) if rep[j]==i)-1) for i in range(m))
    assert total==bound
    ratio=[Q(rng.randrange(1,7),128) for j in range(n)]
    assert total*prodq(1+x for x in ratio)==sum(prodq(ratio[j] for j,b in enumerate(bits) if b)*total for bits in product((0,1),repeat=n))
print('PASS 200 exact literal smaller-profile telescopes and 150 distinct-group ratio/rare subset checks')
# Joint representative union and incidence splitting; no independent events.
for _ in range(180):
    m=rng.randrange(1,10)
    rp=[rng.randrange(m) for j in range(rng.randrange(1,10))]
    rl=[rng.randrange(m) for j in range(rng.randrange(1,10))]
    ro=[rng.randrange(m) for j in range(rng.randrange(0,10))]
    p,l,o=set(rp),set(rl),set(ro);q=len(p|l|o)
    D=max(rl.count(i) for i in l)
    assert len(l)*D>=len(rl)
    assert 3*q>=len(p)+len(l)+len(o)
    # use rational rare base rho=1/2 and cube exponents (no float)
    rho=Q(1,2)
    assert rho**(3*q)<=rho**(len(p)+len(l)+len(o))
    # explicit likelihood key mass allocation using integer incidence.
    assert 3*q*D>=len(rl)+D*len(p)+D*len(o)
print('PASS 180 joint distinct representative union/split incidence checks')
