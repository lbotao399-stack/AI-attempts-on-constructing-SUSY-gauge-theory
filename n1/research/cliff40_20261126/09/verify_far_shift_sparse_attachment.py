#!/usr/bin/env python3
"""Exact finite scalar, noncommutative and periodic-incidence controls.
No numerical physical covariance or full lattice proof is claimed."""
from fractions import Fraction as F
from itertools import product
from math import factorial
from random import Random
rng=Random(442208)

# Grouped matrix powers: genuine noncommuting signed rational 2x2 matrices,
# one scalar body and two explicitly supported attachment labels.
def mm(A,B):return tuple(tuple(sum(x*y for x,y in zip(row,col)) for col in zip(*B)) for row in A)
def I():return ((F(1),F(0)),(F(0),F(1)))
def rn(A):return max(sum(abs(x) for x in row) for row in A)
matcases=0
for _ in range(100):
    mats=[tuple(tuple(F(rng.randrange(-3,4),d) for _ in range(2)) for _ in range(2)) for d in (12,60,60)]
    attach=[set(),{0,1},{1,2}]; root=rng.randrange(4)
    r=F(1,2); eps=sum(rn(A) for A in mats[1:]); assert rn(mats[0])<=r and eps<=F(1,5)
    d=sum(rn(A) for A,S in zip(mats,attach) if root in S)
    rb=r+eps
    for n in range(7):
        total=F(0); hit=F(0); marked=F(0)
        for ids in product(range(3),repeat=n):
            P=I()
            for k in ids:P=mm(P,mats[k])
            p=rn(P); multiplicity=sum(root in attach[k] for k in ids)
            total+=p; hit+=p*(multiplicity>0); marked+=p*multiplicity
        assert total<=rb**n
        assert hit<=marked
        if n:
            assert marked<=n*rb**(n-1)*d
            assert n*rb**(n-1)*d<=(F(7)*d/rb)*rb**n
        else:assert hit==marked==0
        matcases+=1

# Marking any of m insertions cancels the factorial, including weighted
# attachments with repeated labels and overlap at the marked root.
fac=0
for a in [F(0),F(1,5),F(1,2),F(1),F(2),F(5,2)]:
    for d in [F(0),F(1,8),F(1,3),F(1)]:
        for n in range(1,15):
            assert F(n,factorial(n))*d*a**(n-1)==d*a**(n-1)/factorial(n-1)
            assert sum(F(k,factorial(k))*d*a**(k-1) for k in range(1,n+1))==sum(d*a**k/factorial(k) for k in range(n))
            fac+=1

# Exact partition/collar incidences on a periodic 1D factor. 4D Cartesian
# product count multiplies; safe overestimate 5^4 also on short tori.
geom=0; maxhit=0
for s in range(1,17):
    for _ in range(80):
        lengths=[rng.randrange(s,2*s+1) for _ in range(rng.randrange(1,21))]
        L=sum(lengths); start=0; collars=[]
        for l in lengths:
            collars.append({i%L for i in range(start-s,start+l+s)})
            start+=l
        assert start==L
        for i in range(L):
            c=sum(i in Z for Z in collars); assert c<=5; maxhit=max(maxhit,c)
        b=[F(rng.randrange(8),7) for _ in range(L)]
        left=sum(sum(b[i] for i in Z) for Z in collars)
        assert left<=5*sum(b)
        geom+=1

# Root row sum bounds separate exact multiplicity counts for abstract far
# chain residue/anchor selection; no repeated alarm or independent atom.
chains=0
for q in [F(0),F(1,16),F(1,8),F(1,4),F(1,2)]:
    for n in range(1,21):
        closed=sum(F(i+1,i)*q**i for i in range(1,n+1))
        opened=sum((i+2)*q**i for i in range(1,n+1))
        assert closed<=2*q/(1-q)
        assert opened<=q*(3-2*q)/(1-q)**2
        chains+=1
print(f'PASS noncommutative grouped/marked powers {matcases}, factorial marks {fac}, periodic collars {geom} (max incidence {maxhit}), geometric root sums {chains}')
