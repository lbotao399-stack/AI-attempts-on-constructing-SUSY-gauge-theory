"""Exact checks of the four temporal cuts, support geometry and sixteen frame changes."""
from fractions import Fraction
from itertools import combinations, product

rotations = ((1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1))
samples = [(i, j, i ^ j) for i, j in product(range(4), repeat=2)]
assert all(sum(axis) == 0 for axis in zip(*rotations))
for a, b in combinations(range(3), 2):
    assert len({(s[a], s[b]) for s in samples}) == 16
    for i, j in product(range(3), repeat=2):
        assert sum(rotations[s[a]][i]*rotations[s[b]][j] for s in samples) == 0

for n in range(36, 514, 9):
    t = n // 3
    pinned = {k % n for k in (-1, 0, 1, *range(t-2, t+3))}
    cuts = {k for k in range(n) if (k in pinned) != ((k+1) % n in pinned)}
    assert cuts == {1, t-3, t+2, n-2}
    planes = {k // 3 for k in pinned if k % 3 == 0}
    assert planes == {0, n // 9}
    for support in [planes, *(set(range(k, n//3, 3)) for k in range(3))]:
        neighbors = [(c+d) % (n//3) for c in support for d in (-1, 1)]
        assert len(set(neighbors)) == 2*len(support) and support.isdisjoint(neighbors)

counts = {}
for start in (-1, 0, 1):
    for step in (-1, 1):
        for k in range(3):
            bond = min(start+k*step, start+(k+1)*step)
            counts[bond] = counts.get(bond, 0) + 1
assert max(counts.values()) == 3
F = Fraction
lower = (1-F(49,5184))*F(12,173)-F(6,2592)
assert lower == F(827,12456)
assert (lower-F(1,16))/(4+lower-F(1,8)) == F(97,98188)
print("Sixteen frame changes, all color entries, 54 periods, bond counts and signed constants passed.")
