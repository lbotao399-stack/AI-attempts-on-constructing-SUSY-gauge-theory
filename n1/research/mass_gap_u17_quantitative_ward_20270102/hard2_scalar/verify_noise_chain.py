#!/usr/bin/env python3
"""Finite positive-bond/plaquette incidence and exact quaternion orientation check.
The path probability proof uses the analytic donor tail, not this numerical norm check.
"""
from itertools import product, combinations
from random import Random
from fractions import Fraction as Q
import mpmath as mp
mp.mp.dps=70
axes=range(4)
def add(x,mu,N):return tuple((v+(j==mu))%N for j,v in enumerate(x))
def incidence(p,N):
    x,mu,nu=p
    return [(x,mu),(add(x,mu,N),nu),(add(x,nu,N),mu),(x,nu)]
for N in (2,3,4):
    bonds=[(x,i) for x in product(range(N),repeat=4) for i in axes]
    faces=[(x,i,j) for x in product(range(N),repeat=4) for i,j in combinations(axes,2)]
    count={b:0 for b in bonds}
    for p in faces:
        I=incidence(p,N);assert len(set(I))==4
        for b in I:count[b]+=1
    assert set(count.values())=={6}
    rng=Random(20270102+N)
    for _ in range(100):
        K=set(rng.sample(bonds,rng.randrange(min(len(bonds),25)+1)))
        hit=sum(bool(set(incidence(p,N))&K) for p in faces)
        assert hit<=6*len(K)
    print(f'PASS N={N}: every positive bond has exactly six face incidences; 100 subset bounds')

def qmul(x,y):
    a,b,c,d=x;e,f,g,h=y
    return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)
def inv(x):return (x[0],-x[1],-x[2],-x[3])
def unit(rng):
    v=[Q(rng.randrange(-8,9),10) for _ in range(3)]
    t=sum(x*x for x in v);q=((1-t)/(1+t),*(2*x/(1+t) for x in v))
    assert sum(x*x for x in q)==1
    return q
def chord(q):
    t=2-2*q[0];return mp.sqrt(mp.mpf(t.numerator)/t.denominator)
def plaq(q):return qmul(qmul(q[0],q[1]),qmul(inv(q[2]),inv(q[3])))
rng=Random(20270102)
for _ in range(1000):
    base=[unit(rng) for _ in range(4)];E=[unit(rng) for _ in range(4)]
    W=[qmul(e,q) for e,q in zip(E,base)]
    lhs=chord(plaq(W));rhs=chord(plaq(base))+sum(map(chord,E))
    assert lhs<=rhs
print('PASS 1000 exact rational unit-quaternion plaquette products, four oriented/reversed links (high-precision norm comparison)')
