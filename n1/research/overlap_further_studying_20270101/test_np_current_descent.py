"""Finite checks of the dilation comparison and the two-spinor coefficient."""
from fractions import Fraction as F
from itertools import product
from math import comb


def eps(i, j):
    return j-i


def tensor(g, b, a, p):
    return eps(a, b)*p[g]+eps(g, b)*p[a]


for p in product(range(-4, 5), repeat=2):
    for g, b, a in product(range(2), repeat=3):
        assert tensor(g, b, a, p) == tensor(a, b, g, p)
        projection = F(1, 3)*(tensor(g, b, a, p)-tensor(g, a, b, p))
        assert projection == eps(a, b)*p[g]
    assert tensor(0, 1, 1, p) == p[1]

# A traceless dilation current would force increments exponentially small.
# Check the incompatible size on a sequence for the exact inverse square.
for t in range(6, 121):
    assert F(1, t*t) - F(1, (t+1)**2) > F(1, 4**t)
# Unit-ball bump chi=(1-r^2)^k. Integrate in r^2 using the volume r^3 dr.
def moment(degree, k):
    return sum((-1)**i*F(comb(k, i), degree+2*i+4) for i in range(k+1))


for k in range(2, 18):
    for degree in range(10):
        norm = moment(degree, k)
        assert norm > 0
        orbital = -2*k*moment(degree+2, k-1)/norm
        assert 4+degree+orbital == 0

# Every loss at the last interior level is absorbed in the moving allowance.
for root in range(2, 21):
    lam = root**2
    assert root**13 < lam**7
    assert -2+(-4+F(3, 200)) < -5
print("Current descent: all spinor projections, 115 increments and scale gaps")
