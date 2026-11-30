"""Reconstruct the actual projected 4-by-4 observation witness exactly."""

from collections import Counter
from itertools import combinations

from sympy import Matrix


def check_square():
    edges = []
    for y, omitted in enumerate(('133', '223', '332', '213')):
        for x, color in enumerate(omitted):
            edges.append((4*y+x, 4*y+x+1, int(color)))
    for y, omitted in enumerate(('2112', '3311', '1212')):
        for x, color in enumerate(omitted):
            edges.append((4*y+x, 4*y+x+4, int(color)))
    negative = {1: (5, 9), 2: (9, 10), 3: (4, 5)}
    rows = []
    for left, right, omitted in edges:
        for color in range(1, 4):
            if color == omitted:
                continue
            row = [0]*48
            row[3*left+color-1] = 1
            row[3*right+color-1] = -1 if (left, right) == negative[color] else 1
            rows.append(row)
    determinant = Matrix(rows).det(method='domain-ge')
    assert abs(determinant) == 8
    return determinant


def check_spin_access():
    access = Counter()
    for spatial in (1, 2, 3):
        seen = set()
        for plane in combinations(range(4), 2):
            for projection in (set(), {0}):
                seen.add(frozenset(set(plane) ^ {0, spatial} ^ projection))
        assert len(seen) == 12
        access.update(seen)
    assert len(access) == 16 and min(access.values()) == 2
    return sorted(Counter(access.values()).items())


if __name__ == '__main__':
    print('48-by-48 signed incidence determinant:', check_square())
    print('accessible sink directions, number of spin words:', check_spin_access())
