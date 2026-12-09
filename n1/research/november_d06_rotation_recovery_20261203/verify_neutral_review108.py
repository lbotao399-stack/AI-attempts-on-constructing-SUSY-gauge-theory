"""Independent exact arithmetic checks: seam incidence, Haar convolution algebra,
and a uniform separated-angle Gram gap. Q8 counting is a finite noncommutative
test of the substitution; it does not numerically approximate SU(2) Haar.
"""
from fractions import Fraction as Q
from itertools import product
from collections import Counter
from random import Random

# q = (signed basis coefficient, basis index); 0=1, 1=i,2=j,3=k.
G=tuple(product((1,-1),range(4)))
E=(1,0)
def mul(a,b):
    s,i=a; t,j=b
    if i==0 or j==0: return (s*t,i+j)
    if i==j: return (-s*t,0)
    return (s*t*(1 if (i,j) in ((1,2),(2,3),(3,1)) else -1),i^j)
def inv(a): return ((a[0] if a[1]==0 else -a[0]),a[1])
def word(*xs):
    a=E
    for x in xs: a=mul(a,x)
    return a
weights={g:(11 if g==E else 3 if g==(-1,0) else g[1]+4) for g in G}
# exact central and symmetric k, normalized with unit Haar.
def k(g): return Q(8*weights[g],sum(weights.values()))
powers={g:k(g) for g in G}
for _ in range(3):
    powers={g:sum(k(h)*powers[word(inv(h),g)] for h in G)/8 for g in G}
rng=Random(108)
for _ in range(18):
    A=tuple(rng.choice(G) for _ in range(4)); B=tuple(rng.choice(G) for _ in range(4))
    direct=Q()
    for g in product(G,repeat=4):
        t=Q(1)
        for i in range(4): t*=k(word(A[i],g[(i+1)%4],inv(B[i]),inv(g[i])))
        direct+=t/8**4
    residual=sum(powers[word(word(*A),h,inv(word(*B)),inv(h))] for h in G)/8
    assert direct==residual

# Geometric disjointness and periodic flux in integer phase units pi/(2r²).
for L,r in [(17,3),(12,3),(8,2),(20,4),(11,5)]:
    t=lambda x: min(x%(2*r),2*r-x%(2*r)) if x<L//(2*r)*2*r else 0
    angles=[t((x+1)%L)-t(x) for x in range(L)]
    assert sum(angles)==0 and max(map(abs,angles))<=1
    collar=Counter()
    for i,j,z in product(range(L//(2*r)),range(L//(2*r)),range(L)):
        x,y=2*r*i,2*r*j
        for s in range(r):
            collar[(x+s,y,z,0)]+=1
            collar[(x+s,y+r,z,0)]+=1
            collar[(x,y+s,z,1)]+=1
            collar[(x+r,y+s,z,1)]+=1
        assert r*sum(angles[x:x+r])==r*r
    assert all(n==1 for n in collar.values())
    assert sum(collar.values())==4*r*(L//(2*r))**2*L

# S(t) upper bounded by geometric sum of (t²/6)^n (2n+1)!≥6^n.
# Gram determinant lower via the first pair of vector coordinates.
g=Q(3,32)
upper=q1=Q(1)/(1-Q(1,4)**2/6)
upper*=Q(1)/(1-Q(25,16)**2/6)
assert 1-g/upper < Q(39,40)**2
print("18 exhaustive Q8 Haar-sewing substitutions; five periodic flux/disjointness instances; strict Gamma≤39/40 gap in limiting separated-angle rectangles")
