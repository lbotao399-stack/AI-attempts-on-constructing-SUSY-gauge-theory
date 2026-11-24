"""Exact forest geometry and twice-conditioned Wilson normalization."""
from collections import Counter
from fractions import Fraction
from itertools import product


def path(endpoint, scales):
    site = [0] * 4
    for scale in scales:
        for axis in range(4):
            distance = scale * ((endpoint[axis] // scale) % 3)
            for _ in range(distance):
                yield tuple(site), axis
                site[axis] += 1
    assert tuple(site) == endpoint


def loads(side, scales):
    counts = Counter()
    for endpoint in product(range(side), repeat=4):
        edges = tuple(path(endpoint, scales))
        assert len(edges) == sum(endpoint)
        assert len(set(edges)) == len(edges)
        for edge in edges:
            counts[edge] += len(edges)
    return counts


coarse = loads(3, [1])
fine = loads(9, [3, 1])
assert max(fine.values()) == 76788 <= 32 * 6561
assert Fraction(sum(coarse.values()), 81) == Fraction(56, 3)
assert Fraction(sum(coarse.values()), 81 * 16**2) <= Fraction(1, 4)
contact = Fraction(1, 3) + Fraction(1, 9)
assert contact == Fraction(4, 9)
assert Fraction(1, 9) / contact == Fraction(1, 4)
assert 32 * 6561 == 209952
print("6,561 paths, maximal weighted fine-edge load 76,788;"
      " mean squared coarse path length 56/3; contact 4/9, pin 1/4.")
