"""Every 81-path affine first moment, plane-pair variance, and normalized marginal."""

from fractions import Fraction as F
from itertools import combinations, product


planes = list(combinations(range(4), 2))
offsets = list(product(range(3), repeat=4))


def field(point, direction):
    return tuple(
        (point[i] * (direction == j) - point[j] * (direction == i)) * F(1, 2)
        for i, j in planes
    )


def sum_path(steps):
    site = [0] * 4
    result = [F(0)] * 6
    for mu, sign in steps:
        if sign < 0:
            site[mu] -= 1
        result = [old + sign * value for old, value in zip(result, field(site, mu))]
        if sign > 0:
            site[mu] += 1
    return result


summed = [[0] * 6 for _ in planes]
for mu in range(4):
    values = []
    straight = sum_path([(mu, 1)] * 3)
    for offset in offsets:
        connector = [(axis, 1) for axis in range(4) for _ in range(offset[axis])]
        path = connector + [(mu, 1)] * 3 + [(axis, -1) for axis, _ in reversed(connector)]
        actual = [a-b for a, b in zip(sum_path(path), straight)]
        assert actual == [
            3*(offset[i]*(mu == j) - offset[j]*(mu == i)) for i, j in planes
        ]
        values.append(actual)
    means = [sum(column) / 81 for column in zip(*values)]
    for p in range(6):
        for q in range(6):
            entry = sum((r[p]-means[p]) * (r[q]-means[q]) for r in values) / 81
            summed[p][q] += entry
assert summed == [[12 * int(p == q) for q in range(6)] for p in range(6)]
assert F(1, 2) * 12 * 2 / 81 == F(4, 27)
assert -F(3, 16) * 12 * 2 / 81 == -F(1, 18)
assert 14 * (1 + 24 * F(9, 8)) == 392
print("324 ordered paths, 36 curvature entries, exact 12 I_6, 4/27 and -1/18")
