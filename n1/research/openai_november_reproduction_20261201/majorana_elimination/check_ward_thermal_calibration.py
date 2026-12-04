"""Exact thermal moment and sign tests on the all-origin period-36 rows."""
from fractions import Fraction as F
from itertools import permutations, product

from check_rhmc_ward_multiperiod import cross, decimal_bounds
from check_winding_origins import add, difference, times


def signed_volume(columns):
    size = len(columns)
    value = F(0)
    for order in permutations(range(size)):
        inversions = sum(order[i] > order[j] for i in range(size) for j in range(i + 1, size))
        term = (-1)**inversions
        for i, col in enumerate(order):
            term *= columns[col][i]
        value += term
    return value


def check_thermal_calibration(common, calibrated):
    scalar, temporal = common[0]
    assert decimal_bounds(difference(scalar, temporal), 10**12) == (2868525, 2868604)
    assert difference(scalar, temporal)[0] / 2 > F(12, 10**7)

    width = F(4, 10**9)
    box = [[(lo-width, hi+width) for lo, hi in row] for row in calibrated]
    ratio = F(39, 40)
    tests = [difference(first, times(second, (ratio, ratio))) for first, second in box[:2]]
    tests.append(tuple(-edge for edge in reversed(add(*box[1]))))
    assert [decimal_bounds(test, 10**12) for test in tests] == [
        (459, 16337), (859, 16698), (607251, 623290)]
    signs = cross([box, box])[0]
    assert [decimal_bounds(test, 10**18) for test in signs] == [
        (-30901, -20784), (-26464, -1243)]
    assert (1+ratio)/(1-ratio) > F(7, 5)**12

    bounds = midpoint_weight_bounds(box, (F(1,10),F(9,10),F(19,10),F(9,4)))
    assert bounds == [(666, 5811), (784138637, 7793795929),
                      (18226346682, 21311565765), (2028583087, 3085177750)]
    print('Thermal spin obstruction, three signed marks and 64 positive moment-box corners passed.')


def midpoint_weight_bounds(box, support, half_separation=6, scale=10**18):
    """Use all corners since the fitted weights are linear in the six readings."""
    columns = []
    for x in support:
        slope = (x-1/x)/2
        forward, reverse = x**half_separation, x**-half_separation
        columns.append([forward, reverse, -slope*forward, slope*reverse])
    volume = signed_volume(columns)
    assert volume != 0
    assert signed_volume([columns[0][2:], columns[-1][2:]]) != 0
    weights = [[] for _ in support]
    for c1, c2, tau1, tau2, s1, s2 in product(*(v for row in box for v in row)):
        dc2, dc1 = s1+2*tau1, s2+2*tau2
        readings = [(c2+c1)/2, (c2-c1)/2, (dc2+dc1)/2, (dc2-dc1)/2]
        for i in range(len(support)):
            fitted = columns.copy()
            fitted[i] = readings
            weights[i].append(signed_volume(fitted)/volume)
    return [decimal_bounds((min(w), max(w)), scale) for w in weights]


def check_common_energies(calibrated, expected):
    width = F(4, 10**9)
    box = [[(lo-width, hi+width) for lo, hi in row] for row in calibrated]
    support = (F(1,12), F(9,10), F(19,10), F(9,4))
    bounds = midpoint_weight_bounds(box, support)
    assert [value[0] for value in bounds] == expected
    signs = cross([box,box])[0]
    assert all(v[1]<0 for v in signs) or all(v[0]>0 for v in signs)
    return [decimal_bounds(v,10**18) for v in signs]
