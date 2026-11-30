"""Enclose the original normalized Ward products on four measured broad-mass curves."""
import argparse
from fractions import Fraction as F
import lzma
from pathlib import Path

from replay_mass_curve import add, evaluate, minus, num_tangent, parse_curve, records, ward
from replay_periods import cross
from replay_running_rows import log_bounds, read


HERE = Path(__file__).resolve().parent
RADIUS = F(9, 256)
SMALL_CHORD = F(1, 2**70)
LARGE_CHORD = F(1, 2**56)


def projected(curve, cell, derivative=False, chord=SMALL_CHORD):
    radius = chord*(2**31 if derivative else 2**27)
    return [add(value, (-radius, radius)) for value in evaluate(curve, cell, derivative)]


def measure(curve, cell, chord=SMALL_CHORD):
    values = projected(curve, cell, chord=chord)
    num, den = ward(values)
    slope = num_tangent(values, projected(curve, cell, True, chord))
    return num, den, slope



def mass_slope_bounds(curve, cell, chord):
    values = projected(curve, cell, chord=chord)
    differences = projected(curve, cell, True, chord)
    num, den = ward(values)
    num_slope = num_tangent(values, differences)
    c1, c2, t1, t2 = values[:4]
    dc1, dc2, dt1, dt2 = differences[:4]
    den_slope = minus(add(cross(dc1, t2), cross(c1, dt2)),
                      add(cross(dc2, t1), cross(c2, dt1)))
    assert 0 < den[0] or den[1] < 0
    top = minus(cross(num_slope, den), cross(num, den_slope))
    reciprocal = sorted(1/(RADIUS*x*x) for x in den)
    return cross(top, reciprocal)


def hull(bounds):
    lows, highs = zip(*bounds, strict=True)
    return min(lows), max(highs)


def outward(interval, scale):
    lo, hi = interval
    return lo*scale//1, -(-hi*scale//1)


def compare_direct(curve, n, hot, expected):
    low, high = log_bounds(n)
    small, large = F(3, 25)/high/RADIUS, F(3, 25)/low/RADIUS
    assert 0 < small <= large < 1
    for sign, cell in [(-1, (-large, -small)), (1, (small, large))]:
        rows = evaluate(curve, cell)
        direct = expected[n, hot, sign][0]
        for index, interval in enumerate(rows):
            other = direct[index//2][2*(index%2):2*(index%2)+2]
            assert max(interval[0], other[0]) <= min(interval[1], other[1])


def inspect(raw, direct):
    key, curve = parse_curve(raw, radius=RADIUS)
    n, seed, hot, sweeps, origin = key
    assert n in (36, 45) and hot in (0, 1) and seed == 30000000+100*n+hot
    assert (sweeps, origin) == (48, 0) and len(curve[0]) == 17
    assert F(float.fromhex(raw.splitlines()[0].split()[-1].decode())) > F(1, 20)
    assert sum(row.startswith(b'mass_sink ') for row in raw.splitlines()) == 4
    compare_direct(curve, n, hot, direct)
    cells = [measure(curve, (F(j,32)-1, F(j+1,32)-1)) for j in range(64)]
    margins = tuple(hull(values) for values in zip(*cells))
    print(n, hot, 'P, D, dP/du times 10^18:', *(outward(v, 10**18) for v in margins))
    return (n, hot), (raw, curve, cells, margins)



def verify_root(raw, curve):
    for chord, left, right, den_limit, slope_floor in [
        (SMALL_CHORD, F(89975, 10**7), F(89987, 10**7), 252000, 85000),
        (LARGE_CHORD, F(43, 5000), F(47, 5000), 247000, 30000),
    ]:
        brackets = []
        for m in (left, right):
            # A smaller radius at a positive mass reduces the uniform error term.
            _, local = parse_curve(raw, radius=m)
            num, _ = ward(projected(local, (F(1), F(1)), chord=chord))
            brackets.append(num)
        assert brackets[0][1] < 0 < brackets[1][0]
        cells = [(F(j, 32)-1, F(j+1, 32)-1) for j in range(64)]
        results = [measure(curve, cell, chord) for cell in cells]
        den = hull(v[1] for v in results)
        slope = hull(v[2] for v in results)
        quotient = hull(mass_slope_bounds(curve, cell, chord) for cell in cells)
        assert den[1] < -F(den_limit, 10**18) and slope[0] > F(slope_floor, 10**18)
        assert quotient[0] > -81 and quotient[1] < -1
        print('chord', chord, 'bare root interval', left, right,
              'D, dP/du x 10^18', outward(den, 10**18), outward(slope, 10**18),
              'dmW/dm x 1000', outward(quotient, 1000))

    # The same positive sea on the original narrow cap has a separate residual floor.
    _, original = parse_curve(raw)
    cap = []
    for j in range(32):
        cell = F(j,16)-1, F(j+1,16)-1
        num, den = ward(projected(original, cell, chord=LARGE_CHORD))
        assert den[1] < 0
        cap.append(cross(num, (1/den[1], 1/den[0])))
    limits = hull(cap)
    assert limits[0] > F(874, 10000) and limits[1] < F(1029, 10000)
    print('original cap conditional mass x 10000', outward(limits, 10000))


def replay(archive, direct):
    data = {}
    expected = read([direct])
    floors = {}
    for line in lzma.decompress(direct.read_bytes()).decode().splitlines():
        if line.startswith('running_field '):
            _, n, seed, hot, sweeps, origin, _, _, floor = line.split()
            key = tuple(map(int, (n, seed, hot, sweeps, origin)))
            value = F(float.fromhex(floor))
            assert floors.setdefault(key, value) == value
    for _, raw in records(archive, False):
        _, *items, floor = raw.splitlines()[0].decode().split()
        assert floors[tuple(map(int, items))] == F(float.fromhex(floor))
        key, result = inspect(raw, expected)
        assert key not in data
        data[key] = result
    assert set(data) == {(n, h) for n in (36, 45) for h in (0, 1)}
    for key in ((36, 0), (36, 1), (45, 0)):
        num, den, _ = data[key][3]
        if key == (36, 1):
            assert num[0] > 0 and den[0] > 0
        else:
            assert num[1] < 0 and den[1] < 0
    raw, curve, _, _ = data[45, 1]
    verify_root(raw, curve)
    return data


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive', nargs='?', type=Path, default=HERE/'wide_mass_curves.xz')
    parser.add_argument('--direct', type=Path, default=HERE/'ward_running_pilot.xz')
    args = parser.parse_args()
    replay(args.archive, args.direct)
