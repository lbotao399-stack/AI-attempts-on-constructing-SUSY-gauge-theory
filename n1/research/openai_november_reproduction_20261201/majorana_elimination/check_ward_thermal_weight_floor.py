"""Certify the three Ward signs and the thermal moment cone under field reweighting."""
from fractions import Fraction as F
from itertools import product

from check_rhmc_ward_multiperiod import cross, decimal_bounds


def spin_data(point):
    c1, c2, tau1, tau2, s1, s2 = point
    dc2, dc1 = s1 + 2*tau1, s2 + 2*tau2
    return (c2+c1)/2, (c2-c1)/2, (dc2+dc1)/2, (dc2-dc1)/2


def three_tests(point):
    c1, c2, tau1, tau2 = point[:4]
    return c1-F(39, 40)*c2, tau1-F(39, 40)*tau2, -tau1-tau2


def check_thermal_corner(point):
    p, v, dp, dv = spin_data(point)
    assert p > 0 and v > 0
    # Bracket (p/v)^(1/12) outward without evaluating a fractional power.
    lo, hi = F(0), F(16)
    assert hi**12*v > p
    for _ in range(40):
        mid = (lo+hi)/2
        if mid**12*v > p:
            hi = mid
        else:
            lo = mid
    assert lo > 0
    assert -dp > p*(hi-1/hi)/2 and dv < v*(lo-1/lo)/2


def weighted_box(rows, probs, width):
    assert len(rows) == len(probs) and sum(probs) == 1 and min(probs) > 0
    return [[tuple(sum(w*row[channel][spin][end] for w, row in zip(probs, rows, strict=True))
                   + (width if end else -width) for end in (0, 1))
             for spin in (0, 1)] for channel in range(3)]


def negative_spin_tangent(point, x):
    p, v, _, dv = spin_data(point)
    a = (x+1/x)/24
    f = (x-1/x)/2
    return -dv+x**-12*a*p+(f-a)*v


def robust_floor_upper(rows, width, constraints):
    """Nonnegative linear combination of normalized necessary box constraints."""
    units = [[F(i == j) for i in range(6)] for j in range(6)]
    scores = [F(0) for _ in rows]
    for coeff, form in constraints:
        assert coeff > 0
        linear = [form(unit) for unit in units]
        norm = sum(map(abs, linear))
        for i, row in enumerate(rows):
            upper = sum(a*pair[int(a > 0)] for a, pair in zip(linear, sum(row, []), strict=True))
            scores[i] += coeff*(upper/norm-width)
    high = max(scores)
    assert high > 0 > sum(scores)
    return high/(len(rows)*high-sum(scores))


def check_weight_floor(rows):
    assert len(rows) == 8
    width = F(4, 10**9)
    positive = [F(25 if i == 6 else 1, 32) for i in range(8)]
    negative = [F(i, 10**6) for i in (39897, 39897, 39897, 39897, 47148, 39897, 713470, 39897)]
    plus, minus = [weighted_box(rows, w, width) for w in (positive, negative)]

    for box in (plus, minus):
        for corner in product(*sum(box, [])):
            check_thermal_corner(corner)
    marks = list(zip(*(three_tests(point) for point in product(*sum(minus, [])))))
    assert [decimal_bounds((min(values), max(values)), 10**12) for values in marks] == [
        (1, 15879), (2597, 18437), (1371923, 1387963)]

    # For any field law retaining all six coordinate perturbations, these
    # normalized tangent and mark are separately nonnegative on the whole box.
    bound = robust_floor_upper(rows, width, [
        (101111, lambda point: three_tests(point)[0]),
        (1000000, lambda point: negative_spin_tangent(point, F(183, 125)))])
    assert min(negative) == F(39897, 10**6) and bound < F(39903, 10**6)
    bound = robust_floor_upper(rows, F(0), [
        (1, lambda point: negative_spin_tangent(point, F(741, 500)))])
    assert bound < F(40521, 10**6)

    def determinants(first, second):
        return [decimal_bounds(interval, 10**18) for interval in cross([first, second])[0]]

    coefficients = [determinants(x, y) for x, y in ((plus, plus), (plus, minus), (minus, minus))]
    assert coefficients == [[(235581, 256480), (811436, 863323)],
                            [(117062, 140535), (469677, 527619)],
                            [(-76469, -50422), (-72673, -8677)]]
    for column in zip(*coefficients):
        assert column[0][0] > column[1][1] and column[1][0] > column[2][1]

    def segment(t):
        weights = [(1-t)*a+t*b for a, b in zip(positive, negative, strict=True)]
        return weighted_box(rows, weights, width)

    left, right = (segment(F(j, 10000)) for j in (7942, 8644))
    assert determinants(left, left)[0][0] == 12 and determinants(right, right)[0][1] == -14
    assert min(determinants(x, y)[1][0] for x, y in ((left, left), (left, right), (right, right))) == 70724
    print('Eight complete fields: thermal sign margins, weight bounds and regular mixture zero passed.')
