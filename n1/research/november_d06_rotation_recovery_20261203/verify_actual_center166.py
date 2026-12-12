#!/usr/bin/env python3
"""Exact F4 local star fixtures and algebra, no numerical gap computation."""
from collections import Counter, defaultdict
from itertools import combinations
from fractions import Fraction as Q

D=range(4)
O=(0,0,0,0)
E=(O,1)
NONVAR=(((1,0,0,0),1),((0,0,1,0),1),((0,0,-1,0),1))
UNBALANCED=()
MUL=[[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]]
def roster(N, flips):
    def norm(x): return tuple(v%N if N else v for v in x)
    def norm_e(e):return norm(e[0]),e[1]
    def step(x,i,n=1):
        p=list(x);p[i]+=n;return norm(p)
    def col(e):
        x,i=e;p=[v%2 for v in x]; T=0
        for j in D:
            if p[j]: T^=j
        return T^MUL[2^(sum(p)%2)][i]
    def faces(e):
        x,i=e
        for j in D:
            if i==j:continue
            for b in (x,step(x,j,-1)):
                u,v=sorted((i,j))
                yield tuple(sorted(((b,u),(step(b,u),v),(step(b,v),u),(b,v))))
    e=norm_e(E); flips=set(map(norm_e,flips))
    assert col(e)==2 and all(col(z)!=0 for z in flips)
    affected={next(f for f in F if col(f)==0) for j in flips|{e} for F in faces(j)}
    out=defaultdict(list)
    for h in affected:
        assert col(h)==0
        variable=[]; constant=[]
        for F in faces(h):
            assert sorted(map(col,F))==list(D)
            sig=(-1)**sum(j in flips for j in F)
            (variable if e in F else constant).append(sig)
        assert len(variable)<=1
        out[(sum(constant),variable[0] if variable else 0)].append(h)
    return Counter({k:len(v) for k,v in out.items()})
expected_balanced=Counter({(5,-1):3,(5,1):3,(4,0):11,(2,0):2})
expected_single=Counter({(5,1):6})
for N in (None,4,6,8,10):
    u=roster(N,NONVAR);v=roster(N,UNBALANCED)
    print(N,u,v)
    assert u==expected_balanced and v==expected_single

# Exact second jets of |5 + σ exp(tX)| as square then square root.
def sqrt_second_at_zero(value_square, square_dd):
    # integer positive root here is exactly 4 or 6.
    root={16:4,36:6}[value_square]
    return Q(square_dd,2*root)
assert 6*sqrt_second_at_zero(16,10)==Q(15,2)
assert 6*sqrt_second_at_zero(36,-10)==-5

# Sqrt(26+10x)+sqrt(26-10x) strictly drops on |x|≥1/2.
# Square-of-sum is 52+2sqrt(676−100x²).
assert 676-100*Q(1,2)**2==651<676
print("R166 exact affected-star rosters on infinite stencil and four even tori, center trace Hess jets, equatorial separation: PASS")
