"""Two-history sign fluctuation bounds without filling missing cold curves."""
from fractions import Fraction as F
from math import ceil, floor

from replay_periods import cross
from replay_running_orbit_curves import source_checks
from replay_wide_root import HERE, RADIUS, projected

SCALE = 10**21
CUT = SCALE**2 // 10**13
START_PAIRS = [(0, 0), (0, 1), (1, 0), (1, 1)]


def product_difference(a, b, c, d):
    first, second = cross(a, b), cross(c, d)
    return first[0] - second[1], first[1] - second[0]


def orthants(first, second):
    masks = [0]*4
    for origin, left in first.items():
        for other, right in second.items():
            p = product_difference(left[5], right[2], left[4], right[3])
            d = product_difference(left[0], right[3], left[1], right[2])
            for index, (x, y) in enumerate(((p[0], d[0]), (p[0], -d[1]),
                                            (-p[1], d[0]), (-p[1], -d[1]))):
                if x > CUT and y > CUT:
                    masks[index] |= 1 << (45*origin + other)
    return masks


def run():
    curves = source_checks([HERE/'wide_mass_curves.xz', HERE/'ward_running_cold_curve.xz',
                            HERE/'ward_running_hot_curve.xz'],
                           [HERE/'ward_running_pilot.xz', HERE/'ward_running_orbit.xz'])
    assert set(curves[0]) == set(range(31)) and set(curves[1]) == set(range(45))
    expected = {
        'original': [(162,54,56,197), (275,149,242,309), (509,51,37,583), (679,197,129,836)],
        'broad': [(80,15,14,102), (193,99,170,212), (442,17,18,504), (645,133,80,736)]
    }
    broad_intersection = [(75,14,14,97), (179,90,163,204), (405,10,11,484), (605,114,62,697)]
    for name, limit, cells in [('original', 1/(2592*RADIUS), 1), ('broad', F(1), 32)]:
        minima = {pair: [45**2]*4 for pair in START_PAIRS}
        common = {pair: [(1 << (45**2))-1]*4 for pair in START_PAIRS}
        for i in range(cells):
            cell = (-limit + 2*limit*i/cells, -limit + 2*limit*(i+1)/cells)
            rows = {}
            for hot, origins in curves.items():
                rows[hot] = {origin: [(floor(SCALE*lo), ceil(SCALE*hi))
                                      for lo, hi in projected(curve, cell)]
                             for origin, curve in origins.items()}
            for pair in START_PAIRS:
                masks = orthants(rows[pair[0]], rows[pair[1]])
                for index, mask in enumerate(masks):
                    minima[pair][index] = min(minima[pair][index], mask.bit_count())
                    common[pair][index] &= mask
        counts = [tuple(mask.bit_count() for mask in common[pair]) for pair in START_PAIRS]
        assert [tuple(minima[pair]) for pair in START_PAIRS] == expected[name]
        assert counts == (expected[name] if name == 'original' else broad_intersection)
        guaranteed = [min(a, F(b+c, 2), d) for a, b, c, d in zip(*counts, strict=True)]
        assert min(guaranteed) == (54 if name == 'original' else 14)
        print(name, 'ordered origin pairs in each orthant throughout every cell:', counts)
        print('each orthant at every common hot probability: at least', min(guaranteed), 'of 2025')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable certificate assertions')
    run()
