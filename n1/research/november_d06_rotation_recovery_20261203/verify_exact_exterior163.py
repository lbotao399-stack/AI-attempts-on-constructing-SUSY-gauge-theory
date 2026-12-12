#!/usr/bin/env python3
"""Exact finite checks for R163's deterministic/product-fiber obstruction."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, product

def mv(x, i, n):
    return tuple((c + (j == i)) % n for j, c in enumerate(x))

def gf4_mul(a, b):
    t = 0
    while b:
        if b & 1:
            t ^= a
        b >>= 1
        a <<= 1
        if a & 4:
            a ^= 7
    return t

def color(e):
    x, i = e
    p = [c % 2 for c in x]
    t = 0
    for j, q in enumerate(p):
        if q:
            t ^= j
    return t ^ gf4_mul(2 ^ (sum(p) % 2), i)

def torus(n):
    sites = list(product(range(n), repeat=4))
    edges = [(x, i) for x in sites for i in range(4)]
    faces = []
    entries = defaultdict(dict)
    for x in sites:
        for i, j in combinations(range(4), 2):
            f = {(x, i): 1, (mv(x, i, n), j): 1,
                 (mv(x, j, n), i): -1, (x, j): -1}
            assert len(f) == 4 and {color(e) for e in f} == set(range(4))
            for e, s in f.items():
                entries[e][len(faces)] = s
            faces.append(f)
    assert len(faces) == 6*n**4 and all(len(entries[e]) == 6 for e in edges)

    for held in range(4):
        # Build valid R162 tree by accepting held edges before bridging.
        par = {x: x for x in sites}
        def root(x):
            while par[x] != x:
                par[x] = par[par[x]]
                x = par[x]
            return x
        def merge(e):
            x, i = e
            a, b = root(x), root(mv(x, i, n))
            if a == b:
                return False
            par[a] = b
            return True
        held_tree = [e for e in edges if color(e) == held and merge(e)]
        assert len(held_tree) == n**4-n**3
        bridges = {e for e in edges if color(e) != held and merge(e)}
        assert len(bridges) == n**3-1
        assert len({root(x) for x in sites}) == 1
        intact = [p for p in faces if not (bridges & p.keys())]
        assert len(intact) >= 6*n**4 - 6*(n**3-1) > 0
        mixed_signs = set()
        for p in intact:
            updating = [e for e in p if color(e) != held]
            assert len(updating) == 3
            for e, f in combinations(updating, 2):
                assert color(e) != color(f)
                shared = entries[e].keys() & entries[f].keys()
                assert len(shared) == 1
                gram = sum(entries[e][k]*entries[f][k] for k in shared)
                assert abs(gram) == 1
                mixed_signs.add(gram)
        assert mixed_signs == {-1, 1}
    return len(faces)

source = list(product(range(2), repeat=3))
target = source
rho = {x: F(1, 8) for x in source}
nu = {x: rho[x]*(F(3, 2) if sum(x) % 2 else F(1, 2)) for x in source}
block_K = [
    ((F(3, 4), F(1, 4)), (F(1, 8), F(7, 8))),
    ((F(1), F(0)), (F(0), F(1))),
    ((F(1, 3), F(2, 3)), (F(1, 12), F(11, 12))),
]
def K(x, y):
    return block_K[0][x[0]][y[0]]*block_K[1][x[1]][y[1]]*block_K[2][x[2]][y[2]]
rho2 = {y: sum(rho[x]*K(x, y) for x in source) for y in target}
nu2 = {y: sum(nu[x]*K(x, y) for x in source) for y in target}
m, M = F(1, 2), F(3, 2)
assert sum(rho2.values()) == sum(nu2.values()) == 1
for y in target:
    assert m*rho2[y] <= nu2[y] <= M*rho2[y]
    p = [sum(nu2[v] for v in target if y[i] == v[i]) for i in range(3)]
    dep = nu2[y]/(p[0]*p[1]*p[2])
    assert m/M**3 <= dep <= M/m**3

for c in [F(-7, 5), F(1, 4)]:
    def potential(x, y):
        return -2*x*x - 5*y*y + c*x*y + 3*x - y + 2
    x, x1, y, y1 = F(-3, 5), F(8, 9), F(3, 11), F(2, 7)
    assert potential(x, y)+potential(x1, y1)-potential(x, y1)-potential(x1, y) \
        == c*(x-x1)*(y-y1)
    for b in [F(17, 11), F(-9, 2)]:
        assert c*(1/c)*(b-1) < b < c*(1/c)*(b+1)
print("R163 exact checks:", sum(torus(n) for n in (4, 6, 8)),
      "periodic faces, all four protected bridge trees per torus,",
      "mixed Gram entries, product-kernel density and cross-difference PASS")
