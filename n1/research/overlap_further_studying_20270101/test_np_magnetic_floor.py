"""Exact signs, cell choices and error units of the magnetic lower bound."""
from fractions import Fraction as F
from itertools import permutations, product
from math import prod


def gamma(word):
    # Clifford blade on four Euclidean directions
    sign = (-1)**sum(1 for i, a in enumerate(word) for b in word[i+1:] if a > b)
    return sign, tuple(i for i in range(4) if word.count(i) % 2)


for size in range(5):
    for w in product(range(4), repeat=size):
        sign, reduced = gamma(tuple(range(4)) + w)
        if not reduced:
            assert len(set(w)) == 4 and sign == gamma(w)[0]
        else:
            assert len(set(w)) < 4
assert abs(2*(F(1, 3)-F(1, 2))*12*2*4 / 8) == 4


def density(a, b):
    p, q, x, y, z, w = a
    r, s, l, m, n, u = b
    return p*s + q*r - 2*(x*l + y*m + z*n + w*u)


for i in range(4):
    for t in (F(1, 2), F(-1, 2)):
        v = [t if k == i else F(0) for k in range(4)]
        rows = [[F(1, 2), F(1, 2), *v],
                [F(1, 2), F(1, 2), *[-k for k in v]]]
        assert sum(density(a, b) for a in rows for b in rows) == 2
        assert all(density(a, b) == 1 for a, b in permutations(rows))
        assert all(density(a, a) == 0 for a in rows)
# Small singular values are paired on every nontrivial principal plane.
for k in range(2, 40):
    lam = F(1, k*k)
    s = lam*(1-lam)
    assert lam*lam + s == lam
    assert s + (1-lam)**2 == 1-lam
    assert 1+s/lam**2 == 1/lam
for n in (32, 96, 288, 864):
    assert n**8 * F(1, n**2)**4 == 1
    assert n**4 * F(1, n**2)**3 * n == F(1, n)
    assert prod([F(1, n**3)]*4) == F(1, n**12)
for c, h in product(range(1, 9), range(8, 40)):
    for k in range(6, 33, 2):
        assert h**4*F(c, h)**k <= F(c**6, h**2)
for r in range(4, 80):
    # e^{-R_s} bounds both differences. Work in units of log(2).
    assert 3 * F(2**((r+3)//4), 2**(3*r)) <= F(1, 2**r)
print("Magnetic floor: chirality, index, disjoint tests, paired gaps and error powers")
