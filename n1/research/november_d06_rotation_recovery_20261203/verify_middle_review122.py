"""Independent exact F4 spatial link coloring, cylinder supports, analytic guards."""
from itertools import product,combinations
from fractions import Fraction as Q
def omega(v):  # multiplication by X modulo X^2+X+1 over F2
    return ((v<<1) ^ (7 if v&2 else 0))&3
for v in (1,2,3):
    assert omega(v) not in (0,v) and {0,v,omega(v),v^omega(v)}==set(range(4))
a=(0,1,2)
def col(p,m):
    r=omega(a[m]) ^ (p[3]&1)
    for i in range(3):
        if p[i]&1: r^=a[m]^a[i]
    return r
counts=0
for N in (4,6,8):
    def step(p,i):return tuple((u+(i==k))%N for k,u in enumerate(p))
    for p in product(range(N),repeat=4):
        for m,v in combinations(range(4),2):
            square=((p,m),(step(p,m),v),(step(p,v),m),(p,v))
            spatial=[col(q,i) for q,i in square if i<3]
            assert len(set(spatial))==len(spatial);counts+=1
# Sharper cosh(t)-1 <= t²/(2(1-t²/12)), from positive even series ratios.
theta=Q(6,100); c=Q(301,100)
assert Q(16,100)/c<theta and 3/(1-theta**2/12)<c
assert 2*Q(99,100)/c>Q(65,100)
# Independent simple bound log(1/s_inf): check e^1.9901 < 4+sqrt11 < e^1.9902.
def exp_lr(t):
    from math import factorial
    P=sum(t**i/factorial(i) for i in range(25)); term=t**25/factorial(25)
    return P,P+term/(1-t/26)
lo,hi=Q(19901,10000),Q(19902,10000)
assert (exp_lr(lo)[1]-4)**2<11<(exp_lr(hi)[0]-4)**2
r=Q(1177,50000)
assert 8*r*hi+r*r/c<Q(3,8)<8*r*lo+2*r*r/c
print(f"PASS: all {counts} spacetime plaquettes on three even 4-tori, exact four-color field table, optimized Bessel-Cauchy and two distinct-clock threshold guards")
