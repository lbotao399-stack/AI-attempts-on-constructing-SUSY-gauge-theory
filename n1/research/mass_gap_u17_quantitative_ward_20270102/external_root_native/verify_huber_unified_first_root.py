"""Exact finite diagnostics of literal scalar/group and combined reserve algebra."""
from fractions import Fraction as Q
from random import Random
from math import factorial
from itertools import product
rng=Random(172)
# Full adjoint invariant linear covector must vanish, exact half-turns.
for _ in range(120):
    v=[Q(rng.randrange(-8,9),7) for j in range(3)]
    projected=[sum(s[j]*v[j] for s in [(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)])/4 for j in range(3)]
    assert projected==[0,0,0]
    r=Q(rng.randrange(0,81),40)
    if r<=2:
        ksq=r*r*(1-r*r/4)
        assert r*r-ksq==r**4/4 and ksq>=0
# Actual ordered determinant tail integral geometric comparison.
for _ in range(140):
    M=Q(rng.randrange(1,9),3);delta=M*Q(rng.randrange(1,50),100)
    partial=sum((delta/M)**n/n for n in range(1,16))
    assert partial<=delta/(M-delta)
# Positive autocorrelation cannot exceed identity correlation;
# exact finite cyclic diagnostic of Cauchy-Schwarz used by true convolution.
for _ in range(80):
    n=rng.randrange(3,18);f=[Q(rng.randrange(10),10) for j in range(n)]
    c0=sum(v*v for v in f)
    for i in range(n):
        c=sum(f[j]*f[(j+i)%n] for j in range(n))
        assert 0<=c<=c0
# One preselection ledger: all charges aggregated once before preserved rate.
for _ in range(170):
    seeds=rng.randrange(1,9);budget=Q(rng.randrange(10,100))*seeds
    shares=[Q(rng.randrange(5),100)*budget for j in range(8)]
    assert sum(shares)<=Q(32,100)*budget
    source_share=Q(1,8)*budget
    assert budget-sum(shares)-source_share>=budget/2
# Existing optional keys once and numbered exponent copies once coexist.
for _ in range(90):
    a=[Q(rng.randrange(1,8),32) for i in range(3)]
    b=[Q(rng.randrange(1,8),32) for i in range(2)]
    total=Q(0)
    for bits in product((0,1),repeat=3):
        for counts in product(range(4),repeat=2):
            c=Q(1)
            for i,k in enumerate(bits):
                if k:c*=a[i]
            for i,k in enumerate(counts):c*=b[i]**k/factorial(k)
            total+=c
    expected=(1+a[0])*(1+a[1])*(1+a[2])*sum(b[0]**k/factorial(k) for k in range(4))*sum(b[1]**k/factorial(k) for k in range(4))
    assert total==expected
print('PASS 120 full color/chord identities, 140 ordered determinant tail bounds, 80 finite autocorrelation bounds')
print('PASS 170 combined owner reserve splits and 90 exact optional/numbered occurrence ledgers')
