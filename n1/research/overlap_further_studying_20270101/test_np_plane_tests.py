"""Exact time filters, the heat inequality, Fourier output and jet restrictions."""
from fractions import Fraction as Q
from math import comb
from random import Random

rng = Random(42)
heat = 0
for k in (1, 2, 3, 4, 5, 7, 9, 16, 20, 40, 80, 128, 160):
    # Common denominator of all coefficients.
    d = 1 << (k-1)
    c = [(-1)**m*sum(comb(l, m) << (k-1-l) for l in range(m, k))
         for m in range(k)]
    assert sum(c) == d
    assert all(sum(y*(2*i+1)**p for i, y in enumerate(c)) == 0
               for p in range(1, k, 2))
    for a in range(8):
        b = 7
        value = sum(y*a**(2*i)*b**(2*(k-1-i)) for i, y in enumerate(c))
        assert value >= d*b**(2*k-2)
        assert value == sum((b*b-a*a)**l*(2*b*b)**(k-1-l) for l in range(k))
        heat += 1
    if k >= 2:
        assert c[0] > d and c[1] < 0

for K in range(1, 201):
    k, delta = 20*K, Q(1, 4*K)
    assert max(-2+K*delta, 2-k*delta)+max(K*delta, 3-k*delta) == -Q(3, 2)
    assert 2-k*delta == -3

# A plane wave of frequency p shifted by a Fourier mode q of the cutoff.
# Move the output-shape Laplacians, including the exact scale conversion.
for _ in range(1500):
    p = [rng.randrange(10, 101) for _ in range(4)]
    q = [rng.randrange(-9, 10) for _ in range(4)]
    a = rng.randrange(1, 10)
    k = rng.randrange(1, 20)
    square = sum(x*x for x in p)
    shape = 1-Q(a*a, square)*sum(Q(x+y, a)**2 for x, y in zip(p, q))
    moved = -Q(sum(2*x*y+y*y for x, y in zip(p, q)), square)
    assert shape**k == moved**k
    assert 1-Q(a*a, square)*sum(Q(x, a)**2 for x in p) == 0

# Restriction to a plane without normal jets can miss a nonzero rational
# kernel. The Taylor equations after clearing denominators triangularize.
for n in range(1, 42):
    numerator = [0]*n+[rng.randrange(1, 100)]
    den = [rng.randrange(1, 10)]+[rng.randrange(-5, 6) for _ in range(n)]
    coeff = []
    for j, value in enumerate(numerator):
        coeff.append((Q(value)-sum(den[j-i]*coeff[i] for i in range(j)))/den[0])
    assert coeff[:-1] == [0]*n and coeff[-1] != 0
print(f"Planes: {heat} heat values, 200 exponent pairs, 1500 Fourier tests, 41 jets")
