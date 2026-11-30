"""Check both physical Ward products after prescribed October loop observations."""

from argparse import ArgumentParser
from fractions import Fraction as F
from hashlib import sha256
from math import ceil, floor
from pathlib import Path
import sys


def plane_cycles(axes):
    # A serpentine cycle on each 12 by 12 plane. The last row ends below the start.
    ordered = [(i, j) for j in range(12) for i in
               (range(12) if j % 2 == 0 else reversed(range(12)))]
    remaining = sorted(set(range(4)) - set(axes))
    bonds = set()
    for first in range(12):
        for second in range(12):
            points = []
            for i, j in ordered:
                x = [0] * 4
                x[axes[0]], x[axes[1]] = i, j
                x[remaining[0]], x[remaining[1]] = first, second
                points.append(tuple(x))
            assert len(set(points)) == 144
            for x, y in zip(points, points[1:] + points[:1]):
                axis, = [k for k in axes if x[k] != y[k]]
                assert (x[axis] - y[axis]) % 12 in (1, 11)
                bond = (min(x, y), max(x, y))
                assert bond not in bonds
                bonds.add(bond)
    assert len(bonds) == 12**4
    return bonds


def replay(source):
    sys.path.insert(0, str(source))
    from replay_plane_orbit import read, raw_rows, total
    from replay_mass_curve import add, mul_const
    from replay_periods import determinant

    orbit = source / "hot36_plane_orbit.xz"
    price = source / "hot36_center_price.txt"
    assert sha256(orbit.read_bytes()).hexdigest() == "2d20d78e130280a0f566a0e0dac3f19381b7ab8e550917f13cf7d38560f0a9d9"
    assert sha256(price.read_bytes()).hexdigest() == "2eb4a176c6da9baaa906f99ad8e075c75dd75710e5ac567e4783c9b44d901d49"
    measured = read(orbit, False)
    means = {key: mul_const(total(data[0][key] for data in measured.values()), F(1,36))
             for key in measured[0][0]}

    radius, width = F(1, 2**52), F(1, 2**48)
    assert F(22873, 524288) - 16*radius + F(1,2592) - width > F(1,24)
    assert F(float.fromhex(price.read_text().split()[-1])) - 4*radius > F(1,2)
    q = F(80,36**4)
    components = 4*36**4*(q/80)**6 + F(6*36**4,800)*q**10/(1-q)
    assert components/(1-components) < F(3,10**31)

    assert plane_cycles((0,1)).isdisjoint(plane_cycles((2,3)))
    bound = F(67,100)
    assert (1-bound**2)/(2*bound) < F(3,2)/F(91,25)
    power = bound**144
    deviation = (1+power)/(1-power)**3 - 1
    assert 288*deviation < F(1,2**72)
    assert (1-288*deviation)**-2 - 1 < F(1,2**70)
    error = ((576*24 + 1152*24**2)*radius + 72*24**2*width +
             2*72*24*F(3,10**31) + 72*24*216*F(1,2**70))

    rows_by_orbit = {}
    for orbit_name in ("translation", "reflected", "union"):
        boxes = {}
        for key, value in means.items():
            shift, spin, sink, source_plane = key
            transpose = means[shift,spin,source_plane,sink]
            if orbit_name == "reflected":
                value = transpose
            if orbit_name == "union":
                value = mul_const(add(value, transpose), F(1,2))
            boxes[key] = value[0]-error, value[1]+error
        rows = raw_rows(boxes)
        rows_by_orbit[orbit_name] = [sum(rows[i], ()) for i in range(3)]

    for channel in range(3):
        direct = []
        for i in range(4):
            center = sum(data[1][channel][i] for data in measured.values()) / len(measured)
            direct.append(center + (-16 if i % 2 == 0 else 16)*error)
        # The c row sums both planes and is invariant under transposition.
        for name in (("translation",) if channel else rows_by_orbit):
            current = rows_by_orbit[name][channel]
            row = tuple((max if i % 2 == 0 else min)(current[i], direct[i]) for i in range(4))
            assert row[0] <= row[1] and row[2] <= row[3]
            rows_by_orbit[name][channel] = row

    units = 10**14
    endpoints = {
        ("translation", "translation"): ((-352,-338), (-630,-608)),
        ("translation", "reflected"): ((-13,-1), (102,121)),
        ("reflected", "translation"): ((415,439), (-630,-608)),
        ("reflected", "reflected"): ((754,776), (102,121)),
        ("union", "union"): ((198,222), (-264,-243)),
    }
    for (first, second), expected in endpoints.items():
        c, _, s = rows_by_orbit[first]
        tau = rows_by_orbit[second][1]
        num = mul_const(determinant(s, tau), -1)
        den = determinant(c, tau)
        rounded = tuple((floor(lo*units), ceil(hi*units)) for lo, hi in (num,den))
        assert rounded == expected
        assert all(low < lo*units <= hi*units < high
                   for (low, high), (lo, hi) in zip(expected, (num,den)))
        print(first, second, rounded)

    def numerator(x, y, side):
        origins = ("translation", "reflected")
        return sum(a*b*endpoints[first, second][0][side]
                   for first, a in zip(origins, (1-x, x))
                   for second, b in zip(origins, (1-y, y)))

    ymin, ymax = F(608,729), F(630,732)
    assert F(5,6) < ymin < ymax < F(7,8)
    assert numerator(F(3,50), ymax, 1) < 0 < numerator(F(1,10), ymin, 0)
    assert numerator(F(3,10), F(3,10), 1) < 0 < numerator(F(8,25), F(8,25), 0)
    assert 753*710 - 361*22 == 526688


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable certificate assertions")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("physical_period", type=Path)
    replay(parser.parse_args().physical_period.resolve())
