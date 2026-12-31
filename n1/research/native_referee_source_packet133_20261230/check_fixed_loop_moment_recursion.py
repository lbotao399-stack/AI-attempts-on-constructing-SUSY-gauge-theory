"""Exact formal saddle coefficient regression: one-variable finite polynomial model."""
from fractions import Fraction as F
from math import factorial
from functools import lru_cache
import random
import sympy as sp
t,y=sp.symbols("t y")
rng=random.Random(1219)
for case in range(12):
    H=F(rng.randint(1,4)); c=1/H
    s3,s4,j,k=[F(rng.randint(-3,3)) for _ in range(4)]
    # density exp(-Hy²/2)*exp[t*A(y)+t²*B(y)]
    A=sp.Rational(j)*y-sp.Rational(s3)*y**3/6
    B=sp.Rational(k)*y*y/2-sp.Rational(s4)*y**4/24
    def G(q):
        if q%2:return F(0)
        out=F(1)
        for u in range(1,q,2):out*=u*c
        return out
    def integrate(poly):
        return sum(F(v)*G(p[0]) for p,v in sp.Poly(poly,y).terms())
    Q=[sum(A**a*B**b/(factorial(a)*factorial(b)) for b in range(r//2+1) for a in [r-2*b]) for r in range(7)]
    Z=[integrate(q) for q in Q]
    @lru_cache(None)
    def direct(p,r):
        return integrate(y**p*Q[r])-sum(Z[k]*direct(p,r-k) for k in range(1,r+1))
    @lru_cache(None)
    def ibp(p,r):
        if r<0:return F(0)
        if p==0:return F(r==0)
        # E[y^p]=C(p-1)E[y^(p-2)]+t C E[(j-(s3/2)y²)y^(p-1)]
        # +t² C E[(k*y-(s4/6)y³)y^(p-1)]
        return c*((p-1)*ibp(p-2,r) if p>=2 else 0)+c*(j*ibp(p-1,r-1)-s3/2*ibp(p+1,r-1))+c*(k*ibp(p,r-2)-s4/6*ibp(p+2,r-2))
    for p in range(7):
        for r in range(7):
            assert ibp(p,r)==direct(p,r),(case,p,r,ibp(p,r),direct(p,r))
            if (p+r)%2: assert not ibp(p,r)
print("PASS exact normalized fixed-loop recurrence vs direct Gaussian expansion: 588 coefficients")
