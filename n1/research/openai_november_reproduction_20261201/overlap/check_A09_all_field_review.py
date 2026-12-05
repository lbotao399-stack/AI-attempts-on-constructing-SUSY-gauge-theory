"""Exact collar arithmetic and the directional cubical pullback on a test torus."""

from fractions import Fraction
from itertools import combinations, product
from math import prod


def collar():
    h = Fraction(1, 60)
    cap = h / (1 - 8 * h)
    # 2 asin(x/2) <= x/sqrt(1-x²/4), from the integral of its derivative.
    speed_sq = 1 / (1 - cap**2 / 4)
    mixed = Fraction(17, 50)
    assert speed_sq / 9 < mixed**2
    assert Fraction(16, 9) * speed_sq < 2
    assert 1 - 30 * cap > 16 * cap**2 * speed_sq
    assert mixed**2 + 4 * cap**2 / h < Fraction(1, 4)
    # pi² < 10 in Yuan's reconstruction constant.
    assert 5184 * 60 * 10 * h / 4**12 < Fraction(1, 300)
    # Independently check the fundamental-angle recurrence in the main proof.
    fundamental = Fraction(1, 119)
    upper = fundamental / (1 - 12 * fundamental)
    assert upper == Fraction(1, 107)
    assert Fraction(1, 9) + 6 * upper**2 / fundamental < Fraction(1, 5)
    assert 5184 * 60 * 10 * 2 * fundamental / 5**12 < Fraction(1, 100)


def sites(periods):
    return product(*(range(period) for period in periods))


def shift(site, axis, periods):
    result = list(site)
    result[axis] = (result[axis] + 1) % periods[axis]
    return tuple(result)


def boundary_value(cochain, site, directions, periods):
    value = 0
    for axis in directions:
        face = tuple(direction for direction in directions if direction != axis)
        value ^= cochain[site, face] ^ cochain[shift(site, axis, periods), face]
    return value


def collapse(site, directions, split):
    if split in directions and site[split] % 3 != 2:
        return None
    parent = list(site)
    parent[split] //= 3
    return tuple(parent), directions


def cubical_pullback():
    periods = (3, 2, 2, 2)
    faces = tuple(combinations(range(4), 2))
    cubes = tuple(combinations(range(4), 3))
    # Distinct bits check every basis 2-cochain independently over F_2.
    coarse = {cell: 1 << index for index, cell in enumerate(product(sites(periods), faces))}
    boundary = {
        (site, cube): boundary_value(coarse, site, cube, periods)
        for site, cube in product(sites(periods), cubes)
    }
    count = 0
    for split in range(4):
        fine_periods = tuple(period * (3 if axis == split else 1)
                             for axis, period in enumerate(periods))
        fine = {(site, face): coarse.get(collapse(site, face, split), 0)
                for site, face in product(sites(fine_periods), faces)}
        for site, cube in product(sites(fine_periods), cubes):
            assert boundary_value(fine, site, cube, fine_periods) == boundary.get(
                collapse(site, cube, split), 0)
            count += 1
    assert len(coarse) == 6 * prod(periods)
    return len(coarse), count


if __name__ == "__main__":
    collar()
    basis, cubes = cubical_pullback()
    print(f"Collar and twelve-round constants passed; {basis} basis cochains, "
          f"{cubes} fine cube identities across four directional splits.")
