#!/usr/bin/env python3
"""Independent exact Z/8 stationary random local-mask witness; not Wilson dynamics."""
from fractions import Fraction as F
from itertools import product

n = 8
history = list(product((0, 1), repeat=n))
masks = [tuple(int(s[x] or s[(x+1)%n]) for x in range(n)) for s in history]
dens = [F(sum(m), n) for m in masks]
p = sum(dens) / len(dens)
w = [F(sum(m[0]*m[h] for m in masks), len(masks)) for h in range(n)]
base = p**2
r = [v-base for v in w]
assert p == F(3,4)
assert r == [F(3,16), F(1,16), 0, 0, 0, 0, 0, F(1,16)]
assert sum(w)/n == sum(d*d for d in dens)/len(dens) > base
# Fourier coefficients of r: (r0 + 2 r1 cos(2πk/n))/n.
# r0 >= 2|r1| proves nonnegative at every mode, so W-norm is r(0).
assert r[0] >= 2*abs(r[1])
assert r[0] == p*(1-p) < base
v = [1/z-1/base for z in w]
assert v == [F(-4,9), F(-8,45), 0, 0, 0, 0, 0, F(-8,45)]
# With all Fourier coefficients of v <=0, ||v||_W = -v[0].
assert -v[0] >= 2*abs(v[1])
# Inverse non-PSD (a PSD Toeplitz kernel must have its max modulus at 0).
assert 1/w[0] < 1/w[3]
# arbitrary trigonometric covariance macroscopic weighting is unchanged outside local range.
for s in history:
    C = [F(sum(s[x]*s[(x+h)%n] for x in range(n)),n) for h in range(n)]
    assert all(C[h]/w[h]-C[h]/base == C[h]*v[h] for h in range(n))
    assert all(C[h]/w[h]==C[h]/base for h in (2,3,4,5,6))
print("PASS exact Z/8, all 256 Bernoulli configurations; p=3/4, nontrivial DC of centered mask, local inverse defect, full-kernel far constant, inverse non-PSD")
