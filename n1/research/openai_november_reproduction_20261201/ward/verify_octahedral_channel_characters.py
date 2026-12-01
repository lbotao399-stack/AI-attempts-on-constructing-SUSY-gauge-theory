#!/usr/bin/env python3
"""Exact binary-octahedral multiplicities for local marked source channels."""
from fractions import Fraction

# Signed lift pairs contribute equally to these products. Rows from the
# proper cubic group: identity, half-turn about coordinate axis, half-turn
# about an edge, quarter-turn about coordinate axis, third-turn about diagonal.
# (multiplicity, permutation sign, vector trace, spinor trace squared)
classes = [
    (1, +1, 3, 4),
    (3, +1, -1, 0),
    (6, -1, -1, 0),
    (6, -1, 1, 2),
    (8, +1, 0, 1),
]
assert sum(n for n, *_ in classes) == 24

def pair(f):
    return Fraction(sum(n*f(s,t,c2) for n,s,t,c2 in classes),24)

assert pair(lambda s,t,c2: c2) == 1                 # G2 irreducible
assert pair(lambda s,t,c2: s*c2) == 0               # G2 != G1
assert pair(lambda s,t,c2: s*t*c2) == 0             # T1 x G1
assert pair(lambda s,t,c2: t*c2) == 1               # T2 x G1
assert pair(lambda s,t,c2: s*c2*c2) == 0            # G1 tensor cube
assert pair(lambda s,t,c2: s*t*c2*c2) == 1          # T1 x G1 tensor cube
print("PASS: six exact binary-octahedral character pairings")
