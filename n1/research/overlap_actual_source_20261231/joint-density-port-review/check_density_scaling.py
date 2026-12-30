#!/usr/bin/env python3
"""Exact rational mode-factor and scaling regressions; not Fourier convergence proof."""
from fractions import Fraction as Q
from itertools import product
from math import prod
from random import Random
rng=Random(0xA571A)
def scale(B): return 1/(4*(abs(B)+1))
def flatten(x,s):
    k=len(x)
    return [s*x[j][mu] for mu in range(4) for j in range(k)]
def block(y,k,j):
    return [y[mu*k+j] for mu in range(4)]
def inverse(y,k,s):
    return [[v/s for v in block(y,k,j)] for j in range(k)]
def bump(a,t,d):
    # Continuous polynomial surrogate of exact one/zero plateau; only
    # pointwise algebra tested, NOT the real smoothTransition derivatives.
    b=min((t-a)/d,(a+1-t)/d)
    if b<=0:return Q(0)
    if b>=1:return Q(1)
    return b*b*(3-2*b)
def mode(a,n,y,d):
    # Real cutoff amplitude and phase *argument modulo 1*, so exact equality
    # implies equality of e^{2 pi i phase} without floating transcendental.
    return prod((bump(ai,yi,d) for ai,yi in zip(a,y)),start=Q(1)),sum((ni*yi for ni,yi in zip(n,y)),start=Q(0))%1
def mulm(ms):
    ms=list(ms)
    return prod((a for a,p in ms),start=Q(1)),sum((p for a,p in ms),start=Q(0))%1
ns=nb=nm=nz=nw=0
# Nonnegative B with valid finite-coordinate examples; B negative is only
# a norm-bound witness of empty support, but s must remain positive.
for B in (Q(-7),Q(0),Q(1,100),Q(1,7),Q(3,2),Q(13),Q(100000)):
    assert scale(B)>0
    for k in range(13):
        s=scale(B)
        for _ in range(15):
            x=[[abs(B)*Q(rng.randrange(-31,32),31) for _ in range(4)] for j in range(k)]
            y=flatten(x,s)
            # Coordinate flatten is bijection (also tested zero rank).
            assert len(set(mu*k+j for mu in range(4) for j in range(k)))==4*k
            assert all(abs(v)<Q(1,4) for v in y)
            assert inverse(y,k,s)==x
            ns+=1
            for j in range(k):
                assert block(y,k,j)==[s*xx for xx in x[j]]
                nb+=1
            n=[rng.randrange(-20,21) for q in y]
            d=Q(1,4)
            ac=[Q(-1,2)]*len(y)
            # Common positive scaling makes all original coordinate tests
            # fit the inner plateau; rank zero has empty product=1.
            assert mode(ac,n,y,d)[0] == 1
            assert mode(ac,n,y,d)==mulm(mode(block(ac,k,j),block(n,k,j),[s*xx for xx in x[j]],d) for j in range(k))
            nm+=1
            # General distinct cell origins and edge positions. Reproduce
            # exact factorization, not just commutativity with identical a.
            a=[Q(rng.randrange(-6,7),5) for q in y]
            yy=[ai+Q(rng.randrange(-3,14),10) for ai in a]
            assert mode(a,n,yy,d)==mulm(mode(block(a,k,j),block(n,k,j),block(yy,k,j),d) for j in range(k))
            nm+=1
            if k:
                # Any outside coordinate kills the product (common compact).
                q=rng.randrange(len(yy)); yy[q]=a[q]+Q(11,10)
                assert mode(a,n,yy,d)[0]==0
                nz+=1
# Weighted jet estimate from a common support norm bound, including r=0.
for B in (Q(0),Q(1,3),Q(1),Q(4),Q(25),Q(100)):
    for r in range(15):
        for eps in [Q(1,3),Q(1,100),Q(5)]:
            W=max(Q(1),B)
            eta=eps/(2*W**r)
            for t in range(11):
                xnorm=B*Q(t,10)
                dnorm=eta*Q(10-t,10)
                assert xnorm**r*dnorm<=eps/2
                nw+=1
# Explicit failure if mode momentum coordinates are grouped wrongly.
x=[[Q(1),Q(5),Q(3),Q(2)],[Q(6),Q(4),Q(-3),Q(8)]]
s=scale(Q(8)); k=2
a=[Q(-1,2)]*8
n=[1,0,2,7,13,-4,3,9]
y=flatten(x,s)
good=mode(a,n,y,Q(1,4))
wrong=mode(a,n,[s*z for row in x for z in row],Q(1,4))
assert wrong!=good
# Distinct inverse scale/slot errors.
assert inverse(y,k,2*s)!=x
assert abs(flatten(x,Q(1))[0])>Q(1,4)
# Missing weight compensation, or allowing derivative tails outside the
# fixed cube, invalidates the claimed weighted Schwartz estimate.
B=Q(10);r=7;eps=Q(1,10);eta=eps/(2*B**r)
assert B**r*(eps/2)>eps
assert (2*B)**r*eta>eps
# Wrong frequency sign / synthesis order changes the phase.
assert good[1]!=(-good[1])%1
# Strict open unit cell, not only closed: boundary would invalidate seamless
# pullback unless the function vanished there.
assert bump(Q(-1,2),Q(-1,2),Q(1,4))==0
assert bump(Q(-1,2),Q(1,2),Q(1,4))==0
assert bump(Q(-1,2),Q(1,4),Q(1,4))==1
assert bump(Q(-1,2),Q(-1,4),Q(1,4))==1
print(f'PASS {ns} scaled inverse/support cases, {nb} coordinate blocks, {nm} mode amplitude and phase-argument factorizations, {nz} outside-support zeros, {nw} weighted-jet checks.')
print('KILLED six explicit mutations: wrong row-major flattening, wrong inverse scale, no scale, missing weight compensation, escaping common support, wrong Fourier sign.')
print('PASS exact plateau boundary and rank-zero empty product cases; finite analogues are not proofs of smoothness or topology.')
