"""Enumerate seam-free W2 workline footprints; not W5 gas activities."""
from collections import Counter
from itertools import product
from math import e

P = set(product(range(9), repeat=4))
outside = set()
for u in P:
    for j in range(4):
        for d in (-1, 1):
            y = u[:j] + (u[j] + d,) + u[j+1:]
            if y not in P:
                outside.add(y)
res = lambda u: tuple(x % 3 for x in u)
core_inputs = 3**4
positive_bonds = Counter()
crossing_bonds = Counter()
for u in P:
    for j in range(4):
        y = u[:j] + (u[j]+1,) + u[j+1:]
        if y in P:
            positive_bonds[j, res(u)] += 1
        else:
            crossing_bonds[j, res(u)] += 1
        if u[j] == 0:
            z = u[:j] + (-1,) + u[j+1:]
            crossing_bonds[j, res(z)] += 1
cp, cy = (Counter(map(res, S)) for S in (P, outside))
assert len(P) == 6561 and len(outside) == 5832
assert sum(positive_bonds.values()) == 23328 and sum(crossing_bonds.values()) == 5832
assert set(cp.values()) == {81}
for r in cp:
    assert cy[r] == 27 * sum(x != 1 for x in r)
    for j in range(4):
        assert positive_bonds[j,r] == (54 if r[j]==2 else 81)
        assert crossing_bonds[j,r] == (54 if r[j]==2 else 0)
counts = {r: core_inputs*(cp[r]*len(outside)+cy[r]) for r in cp}
print('input sites per patch:',core_inputs,'interior sites:',len(P),'collar sites:',len(outside))
print('one-hop patch incidences across residues:',sorted({cp[r]+cy[r] for r in cp}))
print('single-outlet transition label hits across residues:',sorted(set(counts.values())))
print('conditional one-label ceilings:', [1/(4*e*N) for N in (len(P)+1,len(P)+len(outside))])
