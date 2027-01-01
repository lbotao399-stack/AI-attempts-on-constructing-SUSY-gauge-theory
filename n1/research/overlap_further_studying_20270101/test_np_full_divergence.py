"""Finite controls for the two sums by parts and alignment by a single test."""
from fractions import Fraction as Q
from itertools import combinations, permutations
from random import Random
from math import prod

rng = Random(3036)


def det(a):
    def sign(p):
        return (-1)**sum(x > y for x, y in combinations(p, 2))
    return sum(sign(p)*prod(row[i] for row, i in zip(a, p))
               for p in permutations(range(len(a))))


for n in (6, 12, 24, 54):
    def shift(v, j):
        return [v[(i+j) % n]*(-1 if (i+j)//n else 1) for i in range(n)]

    def delta(v):
        return [a-b for a, b in zip(shift(v, 1), shift(v, -1))]

    for _ in range(10):
        f, c = [[rng.randint(-50, 50) for j in range(n)] for _ in range(2)]
        assert sum(a*b+x*y for a, b, x, y in zip(f, delta(c), delta(f), c)) == 0

C = ((0, 0, 1, 0), (0, 0, 0, 1), (1, 0, 1, 0), (0, 0, 0, 1), (1, 1, 0, 0))
assert abs(det(C[1:])) == 0 and abs(det((C[0],) + C[2:])) == 1
for i in range(1, 101):
    a = [[x+Q(rng.randint(-10, 10), 10000*i) for x in row] for row in C]
    k = [(-1)**j*det([row[:j]+row[j+1:] for row in a[2:]]) for j in range(4)]
    v = [sum(u*w for u, w in zip(k, row)) for row in a]
    assert v[2:] == [0, 0, 0] and abs(v[0]) > Q(9, 10)

    def inner(x, y):
        return sum(u*w for u, w in zip(x, y))

    ell = [Q(rng.randint(-50, 50)), Q(i)]
    kernel = [-ell[1], ell[0]]
    norm2 = inner(ell, ell)
    u = [x+Q(1, 3**(3*i))*y/norm2 for x, y in zip(kernel, ell)]
    v = [2*x+Q(1, 3**(4*i))*y/norm2 for x, y in zip(kernel, ell)]
    lam = inner(u, kernel)/inner(v, kernel)
    residue = [x-lam*y for x, y in zip(u, v)]
    assert inner(residue, kernel) == 0
    assert inner(residue, residue)*norm2 == inner(residue, ell)**2
    assert inner(residue, residue) <= Q(1, 3**(6*i))

eps = Q(1, 100)
assert -Q(3, 2)+eps+Q(1, 2)+eps == -1+2*eps
assert -1+2*eps < -Q(3, 4) < -Q(1, 2)
print("Full divergence: 40 spin circles, 100 perturbed five-row eliminations and alignments")
