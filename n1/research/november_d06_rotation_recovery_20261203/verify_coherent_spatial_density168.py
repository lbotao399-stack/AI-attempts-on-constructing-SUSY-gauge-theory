#!/usr/bin/env python3
from fractions import Fraction as F
from itertools import product

def step(x, i, n=1):
    return tuple(a + (n if j == i else 0) for j, a in enumerate(x))

def mul(a, b):
    return (((a if b & 1 else 0) ^
             ((a << 1) ^ (7 if a & 2 else 0) if b & 2 else 0)))

def color(edge):
    x, i = edge
    p = tuple(t % 2 for t in x)
    t = 0
    for j, z in enumerate(p):
        if z:
            t ^= j
    return t ^ mul(2 ^ (sum(p) % 2), i)

def face(x, i, j):
    return ((x, i), (step(x, j), i), (x, j), (step(x, i), j))

def star(edge):
    x, i = edge
    return [face(step(x, j, n), i, j)
            for j in range(4) if j != i for n in (-1, 0)]

checked = 0
for p in product(range(2), repeat=4):
    for i, first in product(range(4), repeat=2):
        for f in star((p, i)):
            assert set(map(color, f)) == set(range(4))
            base = [e for e in f if color(e) == first]
            assert len(base) == 1
            for f2 in star(base[0]):
                for x, j in f2:
                    for z in (x, step(x, j)):
                        d = tuple(b - a for a,b in zip(p,z))
                        assert max(map(abs, d)) <= 3
                        assert all(0 < 8+q < 17 for q in d)
                        checked += 1
            assert f in star(base[0]) or set(f) in map(set, star(base[0]))

s, theta = F(15,16), F(3,20)
assert theta < F(9,50)
assert 4*s*theta == F(9,16)
assert 4*s*theta-4*F(1,8) == F(1,16)
assert F(1,5)-F(1,2) == -F(3,10)
assert F(1,5)-F(2,3) == -F(7,15)
# Exact max-shell comparator: number of nonnegative four-indices with max=t.
for n in (2,4,8,16,32,64,128):
    normalized = sum(F((t+1)**4-t**4,t*t) for t in range(1,n+1))/n**2
    assert normalized <= 15
print(f"PASS: {checked} exact F4 nested-stencil endpoints, all parities/colors/directions; rational rate, price, and max-shell checks")
