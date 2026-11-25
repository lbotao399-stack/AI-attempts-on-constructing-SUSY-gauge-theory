"""Exact SU(2) inverse-traversal integrations on a cubical surface."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb


def face_cycles():
    for fixed in range(3):
        others = [i for i in range(3) if i != fixed]
        for value in (0, 1):
            cycle = []
            for x, y in ((0, 0), (1, 0), (1, 1), (0, 1)):
                corner = [value] * 3
                corner[others[0]], corner[others[1]] = x, y
                cycle.append(tuple(corner))
            if value != (1 - fixed % 2):
                cycle.reverse()
            yield tuple(cycle)


def directed_edges(face):
    return list(zip(face, face[1:] + face[:1]))


faces = tuple(face_cycles())
for count in range(1, len(faces)):
    for subset in combinations(faces, count):
        uses = Counter(frozenset(edge) for f in subset for edge in directed_edges(f))
        assert 1 in uses.values()
uses = Counter(edge for f in faces for edge in directed_edges(f))
assert len(uses) == 24 and all(n == uses[b, a] == 1 for (a, b), n in uses.items())

# Sum over all eight surviving vertex indices after applying edge orthogonality.
vertices = set(v for f in faces for v in f)
pairs = len(uses) // 2
cube = sum(Fraction(1, 2**(pairs + len(faces))) for _ in product((0, 1), repeat=len(vertices)))
assert cube == Fraction(1, 1024)

def haar_even_moment(k):
    return Fraction(comb(2*k, k), (k+1)*4**k)

assert haar_even_moment(2) - 3 * haar_even_moment(1)**2 == Fraction(-1, 16)
print("62 proper cube subsets, 12 inverse edge pairs, connected sixth 1/1024 and fourth -1/16.")
