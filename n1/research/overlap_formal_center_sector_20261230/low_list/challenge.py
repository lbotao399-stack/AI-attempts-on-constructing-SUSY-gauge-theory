"""Independent subset enumeration and boundary cases for the scalar criterion."""
import runpy
import random
from pathlib import Path
from fractions import Fraction as Q
from itertools import product
from math import prod, comb
m=runpy.run_path(str(Path(__file__).with_name("check_scalar.py")))
def brute(values):
    n=len(values)
    a=[Q(0)]*(n+1)
    for slots in product((0,1), repeat=n):
        a[sum(slots)] += prod(v for v,s in zip(values,slots) if not s)
    return a
rng=random.Random(1655)
total,tests=0,0
for n in range(9):
    for j in range(16):
        xs=sorted([rng.choice([Q(0),Q(1,3),Q(2,3),Q(1),Q(5,2)]) for i in range(n)])
        T=sorted([rng.choice([Q(0),Q(2,7),Q(1,3),Q(3,4),Q(1),Q(5,2)]) for i in range(n)],reverse=True)
        q=1
        while n>4**q: q*=2
        for qq in {q,q+2,8}:
            d=brute([s**(2*qq) for s in xs])
            nxt=brute([s**(4*qq) for s in xs])
            assert m['square_round'](d)==nxt
            for X in (Q(-3,5),Q(0),Q(1),Q(7,3)):
                e=sum(c*(-X)**i for i,c in enumerate(d[::2]))
                o=sum(c*(-X)**i for i,c in enumerate(d[1::2]))
                assert e**2+X*o**2==prod(s**(4*qq)+X for s in xs)
            c=prod(max(t,v) for t,v in zip(T,xs))
            c2=prod(max(2*t,v) for t,v in zip(T,xs))
            A=0
            for r in range(n+1):
                H=prod(xs[r:])**(2*qq)
                assert H<=d[r]<=comb(n,r)*H <= n**r*H
                A+=prod(T[:r])**(2*qq)*d[r]
                tests+=1
            assert c**(2*qq)<=A<=(n+1)*c2**(2*qq)<=3**(2*qq)*c2**(2*qq)
            total+=1
print('Brute subset spectra/degree checks',total,tests)
# q=1, K=24, constant σ=1/2, T=1/4, hence C=C2=(1/2)^24 and A^2=(5/4)^24 C^2.
assert Q(5,4)**24>25
# use σ=(1,1), T=(1/100,10), q=1.
assert 1+2*Q(1,100)**2+Q(1,10)**2<10**2
print('Dropping q growth or sorting fails')
