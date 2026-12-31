from fractions import Fraction as F
from itertools import product
from random import Random
from math import exp, log, pi
import cmath

# Signed coordinate quadrature reproducing exactly S^3 scalar moments, not Haar law.
q=[(s if k==0 else 0) for k in range(4) for s in [-1,1]]
O=[1-x for x in q]
assert sum(O,F(0))/8==1
assert sum((x-1)**2 for x in O)/F(8)==F(1,4)
rng=Random(839)
for _ in range(128):
    raw=[F(rng.randrange(1,100),20) for _ in O]
    Z=sum(raw,F(0))/8
    w=[x/Z for x in raw]
    a=min(w)
    mean=sum(x*y for x,y in zip(O,w))/8
    hv=sum((x-mean)**2 for x in O)/8
    av=sum(y*(x-mean)**2 for x,y in zip(O,w))/8
    assert hv==F(1,4)+(1-mean)**2
    assert av>=a*hv>=a/4

# Exact complex Fourier-integral norm control for discrete unit phases.
ph=[(1,0),(0,1),(-1,0),(0,-1)]
for fs in product(range(4),repeat=4):
    a=sum(x*p[0] for x,p in zip(fs,ph))
    b=sum(x*p[1] for x,p in zip(fs,ph))
    assert a*a+b*b<=sum(fs)**2

# Exact zero formula for two-point probability laws, numerical residual only.
# Actual plaquette Haar/posterior is NOT this toy.
for p in [0.01,0.1,0.25,0.5,0.8,0.99]:
    for D in [0.5,1.,2.]:
        z=(log((1-p)/p)+1j*pi)/D
        assert abs((1-p)+p*cmath.exp(D*z))<1e-13
        assert pi/D<=abs(z)<=2*D/(D*D*p*(1-p))
print('PASS: 128 exact weighted variance controls, 256 exact discrete phase controls, 18 two-point analytic zero residual controls')
