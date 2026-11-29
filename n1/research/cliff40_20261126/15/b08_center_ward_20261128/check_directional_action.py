"""Check all directional forests and the noncommuting open-chain coordinate change."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from random import Random


PLANES = tuple(combinations(range(4), 2))


def direction_tree(selected):
    components = [{i} for i in range(4)]
    edges = []
    for i, j in sorted(PLANES, key=lambda edge: edge not in selected):
        left = next(c for c in components if i in c)
        right = next(c for c in components if j in c)
        if left is not right:
            left.update(right)
            components.remove(right)
            edges.append((i, j))
    parents = []
    reached = {0}
    while len(reached) < 4:
        i, j = next((i, j) for i, j in edges if (i in reached) != (j in reached))
        parent, child = (i, j) if i in reached else (j, i)
        parents.append((parent, child))
        reached.add(child)
    return parents


# Signed quaternion basis 1,i,j,k is encoded by +1,+2,+3,+4.
TABLE = ((1, 2, 3, 4), (2, -1, 4, -3), (3, -4, -1, 2), (4, 3, -2, -1))


def multiply(*word):
    result = 1
    for factor in word:
        sign = 1 if result*factor > 0 else -1
        result = sign*TABLE[abs(result)-1][abs(factor)-1]
    return result


def inverse(q):
    return q if abs(q) == 1 else -q


def check_chains():
    side = 3
    sites = tuple(product(range(side), repeat=4))
    def shift(x, i):
        return tuple((v+1) % side if k == i else v for k, v in enumerate(x))
    rng = Random(149)
    field = {(x, i): rng.choice((-4, -3, -2, -1, 1, 2, 3, 4))
             for x, i in product(sites, range(4))}
    assert multiply(2, 3) == -multiply(3, 2)
    counts = Counter()
    for mask in range(1, 1 << len(PLANES)):
        selected = {p for k, p in enumerate(PLANES) if mask & (1 << k)}
        tree = direction_tree(selected)
        rank = sum(tuple(sorted(edge)) in selected for edge in tree)
        counts[rank] += 1
        rebuilt = {(x, 0): field[x, 0] for x in sites}
        visited = 0
        for j, i in tree:
            for x in sorted(sites, key=lambda site: site[j]):
                if x[j] == 0:
                    rebuilt[x, i] = field[x, i]
                if x[j] == side-1:
                    continue
                face = multiply(field[x, j], field[shift(x, j), i],
                                inverse(field[shift(x, i), j]), inverse(field[x, i]))
                rebuilt[shift(x, j), i] = multiply(inverse(rebuilt[x, j]), face,
                                                   rebuilt[x, i], rebuilt[shift(x, i), j])
                visited += 1
        assert visited == 3*(side-1)*side**3 and rebuilt == field
    assert counts == {1: 6, 2: 19, 3: 38}


def check_error():
    # log2 beta <= log2 N <= N/6 for N>=36. Increments of log2 N
    # are bounded by log2(37/36)<1/6; the starting value passes.
    assert 36**6 <= 2**36 and 37**6 < 2*36**6
    # 1.5*(3*N^3+1)*N/6 <= N^4 for N>=1.
    assert Fraction(3, 2)*4/6 == 1
    prefactor = Fraction(3, 2) + 3 + 30 + Fraction(9, 2) + 1
    assert prefactor == 40
    assert prefactor - Fraction(3, 2)*48*35/36 == -30
    assert prefactor - Fraction(3, 2)*57*35/36 == -Fraction(345, 8)
    assert 48+6*36 < 36**4


if __name__ == "__main__":
    check_chains()
    check_error()
    print("All 63 plane sets passed a noncommuting Haar-coordinate round trip.")
    print("Ranks 1, 2 and 3 occur 6, 19 and 38 times. Signed deletion constants passed.")
