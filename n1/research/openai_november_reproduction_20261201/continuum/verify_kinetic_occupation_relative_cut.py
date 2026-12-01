"""Exact checks: SU(2) loop fusion, Wilson ratios, and shift crossing."""
from collections import Counter
from itertools import product
from fractions import Fraction as Q
from math import factorial

def ch(n):  # 2j
    return Counter({k: 1 for k in range(-n, n + 1, 2)})

def mul(a,b):
    c = Counter()
    for i,x in a.items():
        for j,y in b.items():
            c[i+j] += x*y
    return c

checks=0
for n in range(35):
    target=ch(n+2)
    if n>=1: target += ch(n)
    if n>=2: target += ch(n-2)
    assert mul(ch(2),ch(n)) == target
    checks+=1

def bessel_bounds(n,beta):
    # Taylor positive; beyond term 140 all successive ratios are <= r.
    a=Q(beta,2)**n/Q(factorial(n))
    s=a
    for k in range(1,141):
        a*=Q(beta*beta,4*k*(k+n))
        s+=a
    r=Q(beta*beta,4*141*(141+n))
    assert r<1
    return s, s+a*r/(1-r)

for beta in (4,8,16,32,64):
    for n in range(1,36):
        l,h=bessel_bounds(n,beta)
        l2,h2=bessel_bounds(n+2,beta)
        low,high=l/h2,h/l2
        assert 1<low
        assert Q(4*(n+1)*(n+2),beta*beta)<=low
        assert high<1+Q(2*(n+1),beta)+Q(4*(n+1)*(n+2),beta*beta)
        # For the loop, normalizing the four-edge eigenvalue ratio
        # uses the square of the one-edge ratio, not its square root.
        assert low**2-high**-2 > 0
        checks+=1
    low_even=bessel_bounds(33,beta)[0]/bessel_bounds(35,beta)[1]
    assert low_even**2-low_even**-2 > 1
    checks+=1

for J2 in range(1,9):
    for shift in product((-2,0,2),repeat=4):
        sources=set(product((0,J2-1,J2),repeat=4))
        images=set()
        for j in sources:
            jj=tuple(x+y for x,y in zip(j,shift))
            if min(jj)<0: continue
            assert max(jj)<=J2+2
            images.add(jj)
        assert len(images)==sum(min(tuple(x+y for x,y in zip(j,shift)))>=0 for j in sources)
        checks+=1
print(f"{checks} exact fusion/ratio/crossing groups passed")
