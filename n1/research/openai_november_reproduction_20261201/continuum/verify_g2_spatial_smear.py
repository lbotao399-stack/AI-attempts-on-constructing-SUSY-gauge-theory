#!/usr/bin/env python3
"""Exact Gaussian-rational DFT checks of the local vertex and block mixture."""
from itertools import product
import sympy as s

L = 4
Z = range(L)
I = s.I
Mom = list(product(Z, repeat=2))
checks = 0

def phase(q, x):
    return I ** (sum(a*b for a,b in zip(q,x)) % L)

def add(p,k):
    return tuple((a+b)%L for a,b in zip(p,k))

def delta(j,p):
    return 1 - I**p[j]

def sq(z):
    return s.expand_complex(z*s.conjugate(z)).expand()

# Exact clover-like centered multiplier, shifted positive end sum,
# and lattice product: each of the two input zero momenta is rejected.
for p,k in product(Mom, repeat=2):
    q = add(p,k)
    vp = delta(0,p)*(1+I**(-p[0]))*(1+I**(-p[1]))/4
    vk = delta(1,k)*(1+I**(-k[0]))*(1+I**k[1])/4
    assert sq(vp*vk) <= sum(sq(delta(j,p)) for j in range(2))*sum(sq(delta(j,k)) for j in range(2))
    checks += 1
    for j in range(2):
        assert (delta(j,q)-delta(j,p)-I**p[j]*delta(j,k)).expand()==0
        checks += 1
    if (0,0) in (p,k):
        assert vp*vk==0
        checks += 1

# Arbitrary compact and oscillating complex profiles, arbitrary positive
# momentum diagonals, and one rational DFT in two spatial directions.
profiles = [
    {(0,0):1},
    {(0,0):s.Rational(3,5),(1,2):I*s.Rational(4,5)},
    {x:phase((1,2),x)/4 for x in Mom},
    {x:s.Rational(1,4) for x in Mom},
]
d = {q: s.Rational(1+2*q[0]+3*q[1],5) for q in Mom}
for f in profiles:
    fh = {q:sum(v*phase(q,x) for x,v in f.items())/4 for q in Mom}
    assert sum(sq(v) for v in fh.values())==1
    checks += 1
    mixed = sum(sq(v)*d[q] for q,v in fh.items())
    conv = 0
    for x,v in f.items():
        for y,w in f.items():
            xy=tuple((a-b)%L for a,b in zip(x,y))
            conv += v*s.conjugate(w)*sum(d[q]*phase(q,xy) for q in Mom)/16
    assert s.expand(conv-mixed)==0
    checks += 1
print(f"PASS: {checks} exact Gaussian-rational spatial-smear, momentum and vertex checks")
