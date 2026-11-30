"""Enclose period-45 orbit-averaged Ward polynomials and compare each direct solve."""
import argparse
from fractions import Fraction as F
from itertools import zip_longest
import lzma
from pathlib import Path

from replay_mass_curve import evaluate, parse_curve, records, ward
from replay_periods import cross
from replay_running_rows import log_bounds, read
from replay_wide_root import HERE, RADIUS, SMALL_CHORD, hull, mass_slope_bounds, outward, projected


def mean_curve(curves, weights=None):
    # Pad coefficient powers only. Each original remainder applies on the whole cap.
    if weights is None:
        weights = [1]*len(curves)
    if len(weights) != len(curves) or any(w < 0 for w in weights) or sum(weights) <= 0:
        raise ValueError("Curve weights must be nonnegative and have positive total")
    weight_sum = sum(weights)
    def average(values):
        return sum(w*x for w,x in zip(weights, values, strict=True))/weight_sum
    coefficients, errors, slopes = zip(*curves, strict=True)
    padding = [(F(0), F(0))] * 6
    powers = []
    for degree in zip_longest(*coefficients, fillvalue=padding):
        powers.append([tuple(average(component) for component in zip(*row, strict=True))
                       for row in zip(*degree, strict=True)])
    return (powers, [average(x) for x in zip(*errors, strict=True)],
            [average(x) for x in zip(*slopes, strict=True)])


def source_checks(curve_paths, direct_paths):
    direct = read(direct_paths)
    floors = {}
    for path in direct_paths:
        for line in lzma.decompress(path.read_bytes()).splitlines():
            if line.startswith(b'running_field '):
                words = line.split()
                key = tuple(map(int, words[1:6]))
                assert floors.setdefault(key, words[-1]) == words[-1]
    lo, hi = log_bounds(45)
    scale = 2**54
    small = F((3*scale/(25*hi*RADIUS))//1, scale)
    large = F(-((-3*scale/(25*lo*RADIUS))//1), scale)
    assert 0 < small < large < 1
    fields = {}
    for path in curve_paths:
        for _, raw in records(path, False):
            words = raw.splitlines()[0].split()
            key = tuple(map(int, words[1:6]))
            if key[0] != 45:
                assert path == curve_paths[0] and key[0] == 36
                continue
            n, seed, hot, sweeps, origin = key
            assert seed == 30004500 + hot and hot in (0, 1) and sweeps == 48
            assert 0 <= origin < n and (origin == 0) == (path == curve_paths[0])
            assert floors[key] == words[-1] and F(float.fromhex(words[-1].decode())) > F(1,20)
            assert raw.count(b'mass_sink ') == 4
            parsed_key, curve = parse_curve(raw, radius=RADIUS)
            assert parsed_key == key and len(curve[0]) == (17 if origin == 0 else 12)
            group = fields.setdefault(hot, {})
            assert origin not in group
            group[origin] = curve
            for sign, cell in ((-1, (-large, -small)), (1, (small, large))):
                other = direct[n, hot, sign][origin]
                for j, (a, b) in enumerate(evaluate(curve, cell)):
                    c, d = other[j//2][2*(j%2):2*(j%2)+2]
                    assert max(a, c) <= min(b, d), (key, sign, j)
    return fields


def inspect(curve):
    results = []
    for j in range(128):
        cell = F(j, 64)-1, F(j+1, 64)-1
        p, d = ward(projected(curve, cell))
        assert d[0] > 0 or d[1] < 0, (j, 'unresolved determinant')
        quotient = cross(p, (1/d[1], 1/d[0]))
        results.append((p, d, quotient))
    return [hull(values) for values in zip(*results, strict=True)]


def replay(path, partial, starts):
    fields = source_checks([HERE/'wide_mass_curves.xz', path],
                           [HERE/'ward_running_pilot.xz', HERE/'ward_running_orbit.xz'])
    for hot in starts:
        origins = fields[hot]
        print('hot' if hot else 'cold', 'checked direct endpoint intervals:', 12*len(origins))
        if partial and set(origins) != set(range(45)):
            continue
        assert set(origins) == set(range(45)), 'incomplete orbit'
        curve = mean_curve(list(origins.values()))
        num, den, quotient = inspect(curve)
        print('full orbit on |m| <= 9/256: P and D x 10^18, quotient x 10^4',
              outward(num, 10**18), outward(den, 10**18), outward(quotient, 10000))
        assert den[1] < 0
        if hot:
            assert num[0] > F(13942, 10**18) and num[1] < F(61219, 10**18)
            assert den[0] > F(-576179, 10**18) and den[1] < F(-77816, 10**18)
            slopes = [mass_slope_bounds(curve, (F(j, 64)-1, F(j+1, 64)-1), SMALL_CHORD)
                      for j in range(128)]
            low, high = hull(slopes)
            assert F(-24898, 10000) < low <= high < F(-2927, 10000)
            endpoints = []
            for point in (-1, 1):
                p, d = ward(projected(curve, (F(point), F(point))))
                endpoints.append(cross(p, (1/d[1], 1/d[0])))
            assert endpoints[0][1] < F(-1029, 10000)
            assert endpoints[1][0] > F(-1843, 10000)
            print('hot full mass derivative x 10000:', outward((low, high), 10000))
            print('hot monotone quotient x 10000:', outward((endpoints[1][0], endpoints[0][1]), 10000))
        else:
            assert num[1] < 0


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable certificate assertions')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive', nargs='?', type=Path, default=HERE/'ward_running_hot_curve.xz')
    parser.add_argument('--starts', choices=('hot', 'cold', 'both'), default='hot')
    parser.add_argument('--partial', action='store_true', help='validate completed rows and orbits')
    args = parser.parse_args()
    replay(args.archive, args.partial, {'hot': (1,), 'cold': (0,), 'both': (1, 0)}[args.starts])
