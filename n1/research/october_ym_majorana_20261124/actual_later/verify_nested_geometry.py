"""Check the exact double-staircase plaquette classification and Haar multiplicities."""

from fractions import Fraction
from itertools import combinations, product


def corner(point, plane, side):
    return all(point[mu] % side == side - 1 for mu in plane)


counts = {False: 0, True: 0}
seen = set()
for parent in product(range(3), repeat=4):
    for plane in combinations(range(4), 2):
        ultimate_parent = corner(parent, plane, 3)
        for i, j in product(range(3), repeat=2):
            child = list(3*x for x in parent)
            child[plane[0]] += i
            child[plane[1]] += j
            child = tuple(child)
            assert corner(child, plane, 9) == (ultimate_parent and i == j == 2)
            assert (child, plane) not in seen
            seen.add((child, plane))
            counts[ultimate_parent] += 1
assert counts == {False: 3888, True: 486}
assert 18 + 48 * 56 == 2706
assert 3408 * 48 + 54 < 3408 * 2707 + 54
links = 244 * (1 + 81)
frames = 80 * (1 + 81)
assert (links, frames, 3 * links // 2) == (20008, 6560, 30012)
assert 4 * (81**2 + 81) - frames == links
assert 4 * (81 + 1) == 328
c2 = (1 - Fraction(1, 9)) / 2
assert c2 == Fraction(4, 9) and Fraction(1, 9) / c2 == Fraction(1, 4)
assert Fraction(2, 81) > Fraction(1, 2592)  # sin(pi/18) >= 1/9
print("4374 fine filling faces, 20008 independent links, 6560 orbit frames, exact repeated contact")
