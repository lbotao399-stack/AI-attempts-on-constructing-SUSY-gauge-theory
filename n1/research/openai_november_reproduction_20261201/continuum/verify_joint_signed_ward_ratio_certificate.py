"""Exact finite-support checks of the two-history Ward determinant estimator."""
from fractions import Fraction as F
from itertools import combinations, product
from random import Random

def va(a,b): return tuple(x+y for x,y in zip(a,b))
def vs(a,b): return tuple(x-y for x,y in zip(a,b))
def mul(c,a): return tuple(c*x for x in a)
def mean(a):
    a=list(a)
    return tuple(sum(col)/F(len(a)) for col in zip(*a))
def outer(a,b): return tuple(x*y for x in a for y in b)
def wedge(a,b): return a[0]*b[1]-a[1]*b[0]
def kernel(x,y):
    return mul(F(1,2), tuple(wedge(x[i], y[2])+wedge(y[i],x[2]) for i in range(2)))
def stats(xs):
    d=mean(kernel(x,y) for x,y in product(xs,repeat=2))
    l=[vs(mean(kernel(x,y) for y in xs),d) for x in xs]
    b={(i,j):vs(vs(vs(kernel(x,y),d),l[i]),l[j])
       for (i,x),(j,y) in product(enumerate(xs),repeat=2)}
    assert mean(l)==(0,0)
    assert all(mean(b[i,j] for j in range(len(xs)))==(0,0) for i in range(len(xs)))
    return d,l,b,mean(outer(x,x) for x in l),mean(outer(x,x) for x in b.values())
def psd(a):
    return a[0]>=0 and a[3]>=0 and a[1]==a[2] and a[0]*a[3]>=a[1]*a[2]

rng=Random(2242)
checks=0
for _ in range(19):
    xs=[tuple(tuple(rng.randrange(-4,5) for _ in range(2)) for _ in range(3))
        for _ in range(4)]
    d,l,b,L,B=stats(xs)
    r,c,t=map(mean,zip(*xs))
    assert d==(wedge(r,t),wedge(c,t)); checks+=1
    for n in (2,3,4):
        pairs=list(combinations(range(n),2))
        ds=[]
        for x in product(xs,repeat=n):
            observed=mean(kernel(x[i],x[j]) for i,j in pairs)
            r,c,t=map(mean,zip(*x))
            diag=mean((wedge(a,u),wedge(v,u)) for a,v,u in x)
            fast=vs(mul(F(n,n-1),(wedge(r,t),wedge(c,t))),mul(F(1,n-1),diag))
            assert observed==fast
            ds.append(observed); checks+=1
        assert mean(ds)==d; checks+=1
        cv=mean(outer(vs(v,d),vs(v,d)) for v in ds)
        assert cv==va(mul(F(4,n),L),mul(F(2,n*(n-1)),B)); checks+=1
    for zeta,a in [(F(1,3),F(-2,3)),(F(-2),F(3)),(F(0),F(-3,2))]:
        for x,y in product(xs,repeat=2):
            h=kernel(x,y)
            def transform(v):
                r,c,t=v;return vs(vs(r,mul(a,c)),mul(zeta,t)),c,t
            assert kernel(transform(x),transform(y))[0]==h[0]-a*h[1]
            checks+=1
    grouped=[tuple(mean(v) for v in zip(*xs[k:k+2])) for k in (0,2)]
    d2,l2,b2,L2,B2=stats(grouped)
    assert d2==d and psd(vs(L,L2)) and psd(vs(B,B2)); checks+=3
    for k,g in enumerate(grouped):
        assert l2[k]==mean(l[2*k:2*k+2]); checks+=1
        for j in range(2):
            assert b2[k,j]==mean(b[i,i2] for i in range(2*k,2*k+2) for i2 in range(2*j,2*j+2))
            checks+=1

# Different directions of mean-zero rows give genuine degenerate pair variance.
# On each history r and t are proportional, but the proportionalities differ.
xs=[(r,(0,0),t) for r,t in [
    ((1,0),(1,0)),((-1,0),(-1,0)),((0,1),(0,2)),((0,-1),(0,-2))]]
d,l,b,L,B=stats(xs)
assert d==(0,0) and L==(0,0,0,0) and B[0]>0
assert all(wedge(x[0],x[2])==0 for x in xs)
checks+=2
for p,w in [(F(p,12),F(w,12)) for p,w in product(range(-4,5),repeat=2)]:
    for a in (F(1,8),F(1,2),F(3,2)):
        for sig in (-1,1):
            cert=sig*w>0 and p+a*sig*w>0 and -p+a*sig*w>0
            expected=(w!=0 and ((w>0)==(sig>0)) and abs(p/w)<a)
            assert cert==expected;checks+=1
print(f"{checks} exact joint sign, U-statistic, and conditional covariance checks passed")
