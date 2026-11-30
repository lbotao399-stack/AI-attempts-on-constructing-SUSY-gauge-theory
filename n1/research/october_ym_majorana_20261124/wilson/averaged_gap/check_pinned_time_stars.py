"""Replay the spatial-link Wilson star with every temporal bond held fixed."""

from fractions import Fraction
from itertools import combinations
from math import comb, prod


def shifted(site, axis, direction=1):
    return tuple(value + (direction if index == axis else 0)
                 for index, value in enumerate(site))


def star_cost(speeds, preceding, tilt):
    # The target is along axis zero. Axes one and two are transverse spatial
    # axes. Axis three is the fixed temporal axis.
    near = (0, 0, 0, 0)
    far = shifted(near, 0)
    rotations = {(near, 0): Fraction(1)}
    near_outer = sum(speeds) / 3
    far_outer = 2 * sum(speeds) / (6 + 8 * tilt)
    rotations[shifted(near, 0, -1), 0] = -near_outer
    rotations[far, 0] = -far_outer
    later = {(far, 0)}
    for axis, speed in enumerate(speeds, start=1):
        for endpoint, outward in ((near, speed), (far, -speed)):
            for sign in (-1, 1):
                origin = shifted(endpoint, axis, -1) if sign < 0 else endpoint
                bond = (origin, axis)
                rotations[bond] = sign * outward
                if axis > preceding:
                    later.add(bond)
        minus_helper = (shifted(near, axis, -1), 0)
        plus_helper = (shifted(near, axis), 0)
        rotations[minus_helper] = (1 - 2 * speed) / 6
        rotations[plus_helper] = (1 - 2 * speed) / (6 + 8 * tilt)
        later.add(plus_helper)

    assert all(speed == 0 for (_, axis), speed in rotations.items() if axis == 3)
    # Enumerate the oriented boundary of every incident elementary square.
    origins = {origin for origin, _ in rotations}
    origins |= {shifted(origin, axis, -1) for origin in origins for axis in range(4)}
    wilson = Fraction(0)
    for origin in origins:
        for first, second in combinations(range(4), 2):
            edges = ((origin, first), (shifted(origin, first), second),
                     (shifted(origin, second), first), (origin, second))
            net = sum(sign * rotations.get(edge, 0)
                      for sign, edge in zip((1, 1, -1, -1), edges))
            wilson += net * net
    angular = 8 * tilt * sum(rotations[edge] ** 2 for edge in later)
    return wilson + angular


def four_dimensional_returns(maximum):
    # Interleave the 2k steps on the next axis with the returning steps on
    # previous axes. On the new axis exactly k must go in each direction.
    counts = [1] + [0] * maximum
    for _ in range(4):
        counts = [sum(comb(2 * order, 2 * k) * comb(2 * k, k) * counts[order - k]
                      for k in range(order + 1)) for order in range(maximum + 1)]
    return counts


def verify():
    tilt = Fraction(13, 8)
    speeds = ((5, 5, 0), (16, 6, 0), (21, 21, 0))
    costs = tuple(star_cost(tuple(Fraction(n, 100) for n in row), j, tilt)
                  for j, row in enumerate(speeds))
    assert costs == (Fraction(1493, 300), Fraction(324773, 71250),
                     Fraction(36883, 9500))
    counts = four_dimensional_returns(16)
    assert counts[:4] == [1, 8, 168, 5120]
    entropy = sum(Fraction(counts[j], 2 * j * 8 ** (2 * j)) for j in range(1, 17))
    ratio = prod(1 + 8 * tilt / cost for cost in costs) / 8
    y = (ratio - 1) / (ratio + 1)
    assert 0 < y < 1
    lower_log = 2 * sum(y ** (2 * j + 1) / (2 * j + 1) for j in range(36))
    upper_log = lower_log + 2 * y**73 / (73 * (1 - y*y))
    target = 2 * tilt * Fraction(647, 1000)
    assert Fraction(78, 10**6) < lower_log + entropy - target
    assert upper_log + entropy - target < Fraction(80, 10**6)
    print('Three pinned-time costs, sixteen returns, and 78/10^6 < margin < 80/10^6 passed.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    verify()
