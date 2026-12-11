#!/usr/bin/env python3
"""Independent exact decaying-weight loss and uneven periodic pair fixtures, not Wilson samples."""
from fractions import Fraction as Q
from itertools import product
from math import prod

# For a capped geometric variable P(J>=k)=2^-k (0<=k<=n),
# E[w h(J)] <= s h(k0) + sum_{j>=k0} P(J>=j+1) (h(j+1)-h(j)).
# Give the two marks different, dependent signs; no replica/weight independence.
hits=0
for n in (4,9,17,31):
    p=[Q(1,2**(j+1)) if j<n else Q(1,2**n) for j in range(n+1)]
    assert sum(p)==1
    for B,b2 in ((1,0),(0,1),(23,Q(1,11))):
        def h(j):return B*(j+1)+b2*(j+1)**2
        roster=[[Q((j*13+k*7)%11,10) if j>=k else Q(0) for j in range(n+1)] for k in range(n+1)]
        roster+=[[Q(j>=k) for j in range(n+1)] for k in range(n+1)]+[[Q(0)]*(n+1)]
        for w in roster:
            s=sum(pi*wi for pi,wi in zip(p,w))
            x2=sum(pi*wi*h(j) for j,(pi,wi) in enumerate(zip(p,w)))
            if not s: assert not x2; continue
            k=0
            while Q(1,2**k)>s:k+=1
            # Integrated residual bounded even if k>n or either variance term vanishes.
            residual=sum(Q(h(j+1)-h(j),2**(j+1)) for j in range(k,n))
            env=s*(h(k)+B+b2*(2*k+5))
            assert x2<=s*h(k)+residual<=env
            x=[(-1)**j*(j+1) for j in range(n+1)]
            y=[(j+1)*(j%3-1) for j in range(n+1)]
            xy=sum(pi*wi*xi*yi for pi,wi,xi,yi in zip(p,w,x,y))
            assert xy*xy<=sum(pi*wi*xi**2 for pi,wi,xi in zip(p,w,x))*sum(pi*wi*yi**2 for pi,wi,yi in zip(p,w,y))
            hits+=1

# Sup-norm shell in a periodic lattice, checked in 4D via Cartesian product.
# Uneven final intervals and both sides of the physical storage seam are exercised.
geometry=0; wrap=0
for N,r,l in [(71,14,3),(97,22,4),(107,24,5)]:
    M=N//l
    boxes=[range(i*N//M,(i+1)*N//M) for i in range(M)]
    assert [s for box in boxes for s in box]==list(range(N))
    def d(x,y): return min(abs(x-y),N-abs(x-y))
    for i in range(M):
        bounds=[(min(d(x,y) for x in boxes[i] for y in c),max(d(x,y) for x in boxes[i] for y in c)) for c in boxes]
        near={j for j,(lo,hi) in enumerate(bounds) if lo<=2*r}
        inner={j for j,(lo,hi) in enumerate(bounds) if hi<r}
        assert inner<=near
        # For B^4 vs cartesian combinations of coordinate intervals:
        # number potentially intersecting r<=max_i d_i<=2r.
        near4=len(near)**4-len(inner)**4
        assert 0<near4<=(6*r/l+5)**4
        for j,(lo,hi) in enumerate(bounds):
            if j in near-inner:
                assert lo >= r-2*l and hi <= 2*r+2*l
                if abs(i-j)>M//2: wrap+=1
        geometry+=near4
assert wrap>0
print(f'PASS {hits} dependent fractional-weight tail/weighted-CS checks; {geometry} Cartesian shell incidences in uneven periodic grids, {wrap} seam-wrapped witness intervals.')
