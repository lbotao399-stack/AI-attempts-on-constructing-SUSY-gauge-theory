"""Finite checks for the common domain proof. No hypothesis on the spectral measure."""
from fractions import Fraction as Q
from itertools import product
from math import comb
from random import Random

# Signs in the weighted moment step and the separate zero-energy test.
for e, p, j in product(range(12), range(-21, 22), range(6)):
    lhs = sum((e+s*p)*(e-s*p)**2*p**(2*j) for s in (1, -1))
    assert lhs == 2*e**3*p**(2*j)-2*e*p**(2*j+2)
    assert p*(1+p)**2-p*(1-p)**2 == 4*p*p

# Analytic continuation of individual gap coordinates must use the middle
# gap first whenever there are m+1 fields on each side.
for n in range(2, 202):
    m = (n-1)//2
    gaps = list(range(1, n))
    if n == 2*m+2:
        gaps.remove(m+1)
        gaps.insert(0, m+1)
    for first in (True, False):
        seq = gaps if first else gaps[::-1]
        allowed = all(not i or min(k, n-k) <= m for i, k in enumerate(seq))
        assert allowed == (first or n <= 2*m+1 or n == 2)

# Diagonal profile approximation with arbitrary exterior seminorm orders.
rng = Random(39403)
for _ in range(500):
    r, B, p = rng.randrange(4, 200), rng.randrange(7, 600), rng.randrange(2, 51)
    degree = r+6
    through = B*p+7
    assert 4+r-degree-1 == -3
    assert 4+B*p-through-1+Q(3, 200) < -3
    # A cut depending on p alone can lose the gain.
    assert 4+B*p-2*p-1 > 0
    for u in range(6):
        x = Q(rng.randrange(-8, 9), 2)
        h = Q(rng.randrange(-9, 10), 25)
        power = rng.randrange(u+1, u+24)
        approx = sum(comb(power, i)*x**(power-i)*h**i for i in range(u+1))
        remainder = sum(comb(power, i)*x**(power-i)*h**i for i in range(u+1, power+1))
        assert (x+h)**power == approx+remainder

# Pauli contraction on an axis with the factor two convention.
for E, p in product(range(25), range(-24, 25)):
    entries = [2*(E+p), 2*(E-p)]
    assert (min(entries) >= 0) == (abs(p) <= E)
    assert sum(entries) == 4*E
    if abs(p) <= E:
        assert max(entries) <= 4*E
print("Common domain: spectral moments, 200 induction steps, 500 diagonal cuts and 1225 bounds")
