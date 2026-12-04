"""Certify a projected Ward sign box from three complete period-36 field orbits."""
from fractions import Fraction
from math import ceil, floor

from check_heavy_ward_reflection import readings
from check_ward_thermal_planes import field_means
from check_winding_origins import add, difference, half, times


def widen(interval, radius):
    return interval[0] - radius, interval[1] + radius


def scale(interval, factor):
    return times(interval, (factor, factor))


def calibration():
    fields = field_means(complete=True)
    weights = [(1, 5), (5, 2), (6, 17)]
    denominator = sum(weight for _, weight in weights)
    # The field archive gives normalized fundamental-lift errors per ordered entry.
    q = Fraction(1, 30000)
    tail = 6 * 36**4 * q**6 / (80 * (1-q))
    lift = 2 * 2 * 36 * 105 * max(Fraction(103, 10**27), Fraction(41, 10**26),
                                   tail / (1-tail))
    intervals = {}
    for key in fields[0]:
        ordered = tuple(sum(weight * fields[i][key][end] for i, weight in weights)
                        / denominator for end in (0, 1))
        intervals[key] = widen(ordered, lift)

    radius = Fraction(1, 2 * 10**9)
    skew = difference(intervals[0, 1, 'E', 'B'], intervals[0, 1, 'B', 'E'])
    assert skew[1] < Fraction(-151942, 10**12)
    centers = []
    for spin in (1, -1):
        mixed = half(add(intervals[0, spin, 'E', 'B'], intervals[0, spin, 'B', 'E']))
        centers.append(tuple(widen(x, radius) for x in
                             (intervals[0, spin, 'E', 'E'], mixed, intervals[0, spin, 'B', 'B'])))
    # readings uses the original ordered electric-to-full derivative for tau.
    planes = {key: (value, (0, 0)) for key, value in intervals.items()}
    _, _, _, rows = readings(planes)
    return centers, [widen(x, radius) for x in rows[1]]


def verify():
    centers, (tau1, tau2) = calibration()
    full, difference_source, mixed_source = [], [], []
    for electric, cross, magnetic in centers:
        assert electric[0] > 0 and times(electric, magnetic)[0] > max(map(abs, cross))**2
        total = add(electric, magnetic)
        full.append(add(total, scale(cross, 2)))
        difference_source.append(difference(total, scale(cross, 2)))
        mixed_source.append(difference(electric, magnetic))

    a = difference(tau1, tau2)
    b = scale(add(tau1, tau2), -1)
    assert a[0] > 0 and b[0] > 0 and all(x[0] > 0 for x in difference_source)
    c = a[0] / b[1], a[1] / b[0]
    delta = difference(times(b, full[1]), times(a, full[0]))
    assert full[0][0] > full[1][1] > 0 and delta[0] > 0

    # (1,-1) tested on (B-cA)(1,1)^T; Cauchy bounds the inverse quadratic form.
    mixed = difference(mixed_source[1], times(c, mixed_source[0]))
    squared = max(mixed[0], -mixed[1], 0)**2
    denominator = add(difference_source[1], times(c, difference_source[0]))
    assert squared > 0 and denominator[0] > 0
    # c^(-1/12) <= 5/4, so -12 sinh(log(c)/12) <= 12 ((5/4)-(4/5))/2.
    node = Fraction(5, 4)
    assert node**12 * c[0] >= 1 and c[1] < 1
    bound = 6 * (node-1/node) * delta[1] - 2*b[0]*squared / denominator[1]
    assert bound < 0
    result = (floor(delta[0]*10**18), ceil(delta[1]*10**18), ceil(bound*10**18),
              ceil(1000*bound/delta[1]))
    assert result == (378300, 401801, -3225332, -8027)
    print('10^18 delta/Z^2 lower and upper, 10^18 nP/Z^2 upper, 1000 nP/delta upper:', *result)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable certificate assertions')
    verify()
