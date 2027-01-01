#!/usr/bin/env python3
"""Exact finite diagnostics for the physical block grouping/truncation."""
from fractions import Fraction as Q
from itertools import product
from random import Random
rng=Random(2132)
d=12
def mat(xs):return tuple(tuple(Q(v) for v in row) for row in xs)
def scalar(a,B):return tuple(tuple(a*v for v in row) for row in B)
def add(A,B):return tuple(tuple(x+y for x,y in zip(a,b)) for a,b in zip(A,B))
def mul(A,B):return tuple(tuple(sum(A[i][r]*B[r][j] for r in range(len(A))) for j in range(len(A))) for i in range(len(A)))
def normsq(B):return sum(v*v for row in B for v in row)
I=mat([[int(i==j) for j in range(d)] for i in range(d)])
Z=scalar(0,I)
def elementary(i,j,a):
    return mat([[a if r==i and s==j else 0 for s in range(d)] for r in range(d)])
# On inner/outer thresholds the ACTUAL Real.smoothTransition values are
# exactly 0 and 1. In the transition strip its true factor is in [0,1].
# Exact rational samples exercise the algebraic envelope for all sampled
# allowed factors; not a numeric substitute for the actual smooth function.
def clip_plateau(B,r2):
    h=normsq(B)
    if h<=r2:return B
    if h>=4*r2:return Z
    raise ValueError('transition factor not evaluated by this diagnostic')
counts={'HS block algebra':0,'plateau/envelope':0,'fine read sets':0,'periodic site balls':0,'grouping':0}
killed={}
assert normsq(I)==12
killed['forget twelve-column HS normalization']=normsq(I)!=1
for _ in range(40):
    A,B=(mat([[rng.randrange(-3,4) for j in range(d)] for i in range(d)]) for _ in range(2))
    assert normsq(mul(A,B))<=normsq(A)*normsq(B)
    counts['HS block algebra']+=1
for radius in (Q(1,3),Q(1),Q(5,2)):
    r2=radius**2
    for x in (Q(0),Q(1,2),Q(1),Q(3,2),Q(2),Q(3)):
        B=elementary(0,0,radius*x)
        if x<=1 or x>=2:
            C=clip_plateau(B,r2)
            assert C==(B if x<=1 else Z)
            counts['plateau/envelope']+=1
        else:
            for chi in [Q(0),Q(1,7),Q(1,2),Q(1)]:
                assert normsq(scalar(chi,B))<=4*r2
                counts['plateau/envelope']+=1
    # Individual path clipping is NOT clipping the complete block.
    A=elementary(0,0,3*radius); B=elementary(0,0,-Q(5,2)*radius)
    correct=clip_plateau(add(A,B),r2)
    wrong=add(clip_plateau(A,r2),clip_plateau(B,r2))
    assert correct!=wrong
    killed['clip paths before summing complete block']=True
    # Every entry looks small; the COMPLETE 12x12 block is outside.
    C=mat([[radius for _ in range(d)] for _ in range(d)])
    assert clip_plateau(C,r2)==Z and C!=Z
    killed['clip entries instead of full HS block']=True
    assert clip_plateau(elementary(0,0,radius),r2)!=Z
    killed['exclude inner plateau boundary']=True
for N in range(1,6):
    sites=list(product(range(N),repeat=4))
    def dist(x,y):return max(min((a-b)%N,(b-a)%N) for a,b in zip(x,y))
    x=(0,)*4
    for r in range(0,4):
        ball={y for y in sites if dist(x,y)<=r}
        assert len(ball)<=(2*r+1)**4
        counts['periodic site balls']+=1
    for k in (1,2):
        y=tuple(1%N for _ in range(4))
        region={z for z in sites if dist(x,z)<=2*k+2 or dist(y,z)<=2*k+2}
        first=set();second=set()
        for z in region:
            f=tuple(2*v+1 for v in z)
            for mu in range(4):
                zz=tuple((v+(j==mu))%N for j,v in enumerate(z))
                if zz not in region:continue
                first.add((f,mu))
                second.add((tuple((v+(j==mu))%(2*N) for j,v in enumerate(f)),mu))
                counts['fine read sets']+=1
        assert first.isdisjoint(second) and len(first)==len(second)
        killed['omit second hard-two fine constituent']=bool(second-first)
# Bound on the source coefficient 2sqrt(12) by 7; exact rationals,
# no floating-point choice of grouping scale.
rho=Q(511,512); q0=Q(1023,1024)
k=1
while 7*(4*k+1)**4*(rho/q0)**k>=1:
    k*=2
    assert k<=262144
assert 7*(4*k+1)**4*(rho/q0)**k<1
counts['grouping']+=1
print('checked conservative explicit group length',k)
# Off support, the grouped block may not commute with physical T.
A=mat([[1,1],[0,1]]); T=mat([[1,0],[1,1]])
assert mul(A,T)!=mul(T,A)
killed['reverse grouped power / remainder order']=True
assert len(killed)==6 and all(killed.values()),killed
print('exact checks',counts)
for name in sorted(killed):print('KILLED',name)
print('PASS')
