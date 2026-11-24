"""Check the four original clover words, their private links and normalizations."""

from fractions import Fraction
from itertools import combinations


def step(x, axis, sign):
    point = list(x)
    point[axis] += sign
    return tuple(point)


def plaquette(base, first, second):
    edges = set()
    point = base
    for axis, sign in (first, second, (first[0], -first[1]), (second[0], -second[1])):
        dest = step(point, axis, sign)
        edges.add((point if sign > 0 else dest, axis))
        point = dest
    assert point == base
    return edges


def check_plane(mu, nu):
    zero = (0, 0, 0, 0)

    def placed(x, y):
        site = list(zero)
        site[mu], site[nu] = x, y
        return tuple(site)

    clover = [
        plaquette(zero, (mu, 1), (nu, 1)),
        plaquette(zero, (nu, 1), (mu, -1)),
        plaquette(zero, (mu, -1), (nu, -1)),
        plaquette(zero, (nu, -1), (mu, 1)),
    ]
    selected = {(placed(1, 0), nu), (placed(-1, 1), mu),
                (placed(-1, -1), nu), (placed(0, -1), mu)}
    assert all(len(square & selected) == 1 for square in clover)
    assert set.union(*(square & selected for square in clover)) == selected
    for base, axis in selected:
        incident = []
        for other in range(4):
            if other != axis:
                incident += [plaquette(base, (axis, 1), (other, sign)) for sign in (1, -1)]
        assert len(incident) == 6 and all(len(square & selected) == 1 for square in incident)


for first, second in combinations(range(4), 2):
    check_plane(first, second)
clover_color_variance = 4 * Fraction(1, 4)**2 / 6
assert clover_color_variance == Fraction(1, 24)
assert 3 * clover_color_variance == Fraction(1, 8)
assert 3 * Fraction(1, 2 * 6) == Fraction(1, 4)
print("Six oriented clovers, four private links and 24 single-edge physical staples per plane: exact")
print("Color variance 1/24, squared clover sum 1/8, plaquette mean lower comparison 1/4")
