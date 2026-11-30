"""Exact neutral-line comparison with the October flat cell (issue 149)."""

from fractions import Fraction as F
from itertools import permutations, product
from math import factorial


def paths(endpoint):
    for order in permutations(i for i, value in enumerate(endpoint) if value):
        site = [0] * 4
        route = []
        for axis in order:
            route.append((tuple(site), axis, endpoint[axis]))
            site[axis] = endpoint[axis]
        yield tuple(route)


def cell_rows():
    sites = list(product((-1, 0, 1), repeat=4))
    routes = {site: list(paths(site)) for site in sites}
    rows = []
    for depth in range(5):
        site = (1,) * depth + (0,) * (4 - depth)
        left = routes[site][0]
        total, moment, defect = ([F(0)] * 9 for _ in range(3))
        for end, right_paths in routes.items():
            distance = sum((v - w) ** 2 for v, w in zip(site, end))
            weight = F(1, 81 * len(right_paths))
            for right in right_paths:
                shared = len(set(left).intersection(right))
                degree = len(left) + len(right) - 2 * shared
                total[degree] += weight
                moment[degree] += weight * F(distance, 4)
                prefix = 0
                for first, second in zip(left, right):
                    if first != second:
                        break
                    prefix += 1
                if shared > prefix:
                    defect[degree] += 2 * weight
        size = sum(sum(x != 0 for x in v) == depth for v in sites)
        rows.append((size, total, moment, defect))
    defects = [{k: c for k, c in enumerate(d) if c} for _, _, _, d in rows]
    assert defects == [{}, {}, {}, {4: F(1,243), 5: F(1,486)},
                       {4: F(1,486), 5: F(1,243), 6: F(1,243)}]
    return rows


def value(coefficients, q):
    return sum(coefficient * q**i for i, coefficient in enumerate(coefficients))


def bessel(order, z):
    term = (z/2)**order / factorial(order)
    total = term
    for k in range(1, 25):
        term *= z*z / (4*k*(k+order))
        total += term
    ratio = z*z / (4*25*(25+order))
    assert 0 < ratio < 1
    return total, total + term * ratio / (1-ratio)


def first_gap(a):
    assert a > 0
    return 3*a/(1+a)


def certify():
    rows = cell_rows()
    lo_mass = -F(1,2592)
    floor = -F(3,2591)
    assert F(1,18) - F(22,21)**2/1944 > F(1,19)

    def moments(q):
        flat, radial, square, defects = F(0), F(0), F(0), []
        for size, total, moment, defect in rows:
            row_value = value(total, q)
            flat += F(size,81)*row_value
            radial += F(size,81)*value(moment, q)
            square += F(size,81)*row_value**2
            defects.append(value(defect, q))
        return flat, radial, square, max(defects)

    cosine = F(17,18)
    q0 = F(9,20)
    w = ((1+2*cosine*q0)/3)**8
    total = ((1+2*q0*q0)/3)**4
    w1 = ((1+2*cosine)/3)**8
    assert total/w > 1/w1
    for z, start, target, margin_floor in (
        (F(339,100), 283, F(1,72)+F(1,50000), F(1,100000)),
        (F(91,25), 308, F(1,64)+F(1,2500), F(1,16000)),
    ):
        assert bessel(3,z)[0]/bessel(1,z)[1] > F(start,1000)
        margins = []
        for j in range(start,450):
            left, right = F(j,1000), F(j+1,1000)
            A, _, _, _ = moments(left)
            _, C, N, error = moments(right)
            trial = target+error
            margins.append(first_gap(lo_mass+F(1,9*19))-trial)
            for r, R in ((F(0), F(9,100)), (F(9,100), F(1,3))):
                angle = (2*F(314,100)/3-R)/3
                high = first_gap(lo_mass+angle**2/2-angle**4/24)-trial
                central = first_gap(lo_mass+r*r/19) if r else floor
                expect = A-R*R*C/2
                assert high > 0 and expect > 0 and N >= expect**2
                margins.append(central+expect-trial-(N-expect**2)/high)
        assert min(margins) > margin_floor
        h = F(1,3)-target
        for angle, expected in ((F(1,9), target), (F(5,9), F(1,3))):
            assert first_gap(lo_mass+angle**2/2-angle**4/24) > expected
        tail = floor-target + w*h/(h+total-w)
        assert tail > 0
        print(f'z >= {z}, target {target}, {450-start} intervals')
        print('smallest radial or exterior margin', min(margins))
        print('rank-one Schur margin', tail)


if __name__ == '__main__':
    certify()
