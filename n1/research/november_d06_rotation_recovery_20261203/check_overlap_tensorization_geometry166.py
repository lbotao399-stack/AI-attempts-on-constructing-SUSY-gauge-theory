"""Exact small circle, proper arc and projection-angle fixtures for R166."""
from fractions import Fraction as F
from math import isqrt

proper = cyclic = gram = 0
for N in (512, 514, 648, 776, 800, 1024):
    w = isqrt(N)
    a = {i % N for i in range(-w, N//2+w)}
    b = {i % N for i in range(N//2-w, N+w)}
    assert len(a | b) == N and len(a & b) == 4*w
    assert 4*len(a) <= 3*N and 4*len(b) <= 3*N
    c, d = sorted(a-b), sorted(b-a)
    assert min(c[0]+N-d[-1],d[0]-c[-1]) == 2*w+1
    # Translation symmetry makes the average multiplicity site-independent.
    multiplicities = [sum((x-s) % N in a and (x-s) % N in b for s in range(N)) for x in range(N)]
    assert set(multiplicities) == {4*w}
    cyclic += 1
    for L in range(240, 3*N//4+1, 13):
        w = isqrt(L)
        visits = [0]*(L+1)
        S = range((L+2)//3, 2*L//3+1)
        for s in S:
            assert 4*(s+w)<=3*L and 4*(L-s+w)<=3*L
            lo, hi = s-w, s+w
            assert 0 < lo < hi < L
            assert min(2*w+1, N-L+1) >= w
            visits[lo] += 1
            visits[hi] -= 1
            proper += 1
        total = 0
        for d in visits:
            total += d
            assert 0 <= total <= 2*w
        assert total == 0 and 3*len(S) >= L-2
        assert F(2*w,len(S)) <= F(7*w,L)

for p in range(-20,21):
    t = F(p,7)
    x,y = (1-t*t)/(1+t*t),2*t/(1+t*t)
    assert x*x+y*y == 1
    rho = abs(x)
    # P_x=diag(1,0); P_y projects onto line (x,y).
    d1,d2,off = rho-x*x,1+rho-y*y,-x*y
    assert d1>=0 and d2>=0 and d1*d2-off*off==0
    gram += 1
print(f'R166 exact overlap audit: {proper} proper-arc cuts, {cyclic} cyclic covers, {gram} projection angles PASS')
