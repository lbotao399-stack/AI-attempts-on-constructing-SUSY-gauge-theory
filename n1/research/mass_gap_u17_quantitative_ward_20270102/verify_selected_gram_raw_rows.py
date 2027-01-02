from fractions import Fraction as F
import random
from math import ceil
rng=random.Random(20270102)
for t in range(1000):
    n=rng.randrange(1,14); m=rng.randrange(1,15)
    P=[rng.randrange(2) for _ in range(n)]
    K=[{i for i in range(n) if rng.randrange(3)==0} for _ in range(m)]
    L=[[F(rng.randrange(-8,9),rng.randrange(1,8)) if i in K[a] else F(0)
        for i in range(n)] for a in range(m)]
    S=[int(any(P[i] for i in K[a])) for a in range(m)]
    raw=[F(rng.randrange(-8,9),rng.randrange(1,8)) for a in range(m)]
    frozen=[F(0) if P[i] else F(rng.randrange(-6,7),rng.randrange(1,8)) for i in range(n)]
    u=[[L[a][i]*P[i] for i in range(n)] for a in range(m)]
    sl=[[S[a]*L[a][i]*P[i] for i in range(n)] for a in range(m)]
    sf=[S[a]*(raw[a]+sum(L[a][i]*frozen[i] for i in range(n))) for a in range(m)]
    assert sl==u
    O=[i for i in range(n) if rng.randrange(2)]
    for i in O:
        assert sum(sl[a][i]*sf[a] for a in range(m))==sum(
            u[a][i]*(raw[a]+sum(L[a][j]*frozen[j] for j in range(n))) for a in range(m))
        for j in O:
            assert sum(sl[a][i]*sl[a][j] for a in range(m))==sum(u[a][i]*u[a][j] for a in range(m))
# Actual centered parent upper bound: periodic nearest representative with arbitrary common integer shift.
for t in range(10000):
    L=rng.randrange(2,40); M=rng.randrange(10,200); n=L*M
    shift=rng.randrange(n)
    x=rng.randrange(n); d=rng.randrange(-2*n,2*n+1)
    y=(x+d)%n
    p=lambda a:((a+shift)%n)//L
    dist=lambda a,b,N:min((a-b)%N,(b-a)%N)
    assert dist(p(x),p(y),M)<=ceil(dist(x,y,n)/L)+1
# Actual active center no-hole counterexample using doubled physical fine midpoints.
L=10; M=10000; n=L*M; r=100
x=1001*L+4; y=999*L+4
assert min(x//L,M-x//L)>10*r
assert min(y//L,M-y//L)<=10*r
assert abs((2*x+1)-(2*y+1))<=L*r//10
print('PASS 1000 exact rational selected row/normal equations; 10000 periodic centered-parent bounds; active-window boundary counterexample')
