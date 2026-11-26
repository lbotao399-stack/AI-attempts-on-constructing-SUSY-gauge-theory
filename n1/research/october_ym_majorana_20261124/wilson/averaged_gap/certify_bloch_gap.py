"""Rational lower bound for every thermal Bloch fiber of the flat second mean."""
from fractions import Fraction as F
from itertools import permutations, product
from math import factorial


def shell_polynomials():
    sites = list(product((-1, 0, 1), repeat=4))
    masks = []
    ids = {}
    for end in sites:
        paths = []
        for order in permutations(i for i, component in enumerate(end) if component):
            x = [0]*4
            mask = 0
            for direction in order:
                edge = (tuple(x), direction, end[direction])
                mask |= 1 << ids.setdefault(edge, len(ids))
                x[direction] += end[direction]
            paths.append(mask)
        masks.append(paths)
    assert len(ids) == 216
    rows = []
    for depth in range(5):
        fixed = (1,)*depth + (0,)*(4-depth)
        left = masks[sites.index(fixed)][0]
        row = [F(0)]*9
        second = [F(0)]*9
        for end, paths in zip(sites, masks):
            square = sum((x-y)**2 for x, y in zip(fixed, end))
            for right in paths:
                degree = (left ^ right).bit_count()
                row[degree] += F(1, 81*len(paths))
                second[degree] += F(square, 4*81*len(paths))
        size = sum(sum(x != 0 for x in v) == depth for v in sites)
        rows.append((size, row, second))
    return rows


def evaluate(coefficients, q):
    return sum(c*q**i for i, c in enumerate(coefficients))


def bessel_bounds(order, z, terms=24):
    # Positive series, with a geometric upper bound for the omitted tail.
    term = (F(z, 2)**order)/factorial(order)
    total = term
    for k in range(1, terms+1):
        term *= F(z*z, 4*k*(order+k))
        total += term
    ratio = F(z*z, 4*(terms+1)*(order+terms+1))
    assert 0 < ratio < 1
    return total, total + term*ratio/(1-ratio)


def certify():
    rows = shell_polynomials()
    floor = -F(3,2591)
    target = F(1,72)
    high = F(1,3) - target
    for angle, threshold in ((F(1,9), target),(F(5,9), F(1,3))):
        fine = -F(1,2592) + angle**2/2 - angle**4/24
        assert 3*fine/(1+fine) > threshold

    i1, i3 = bessel_bounds(1, 3), bessel_bounds(3, 3)
    assert i3[1]/i1[0] < F(1,4)
    upper_trial = sum(F(size,81)*evaluate(row,F(1,4)) for size,row,_ in rows)
    assert upper_trial == F(926531,71663616) < target

    i1, i3 = bessel_bounds(1, 4), bessel_bounds(3, 4)
    assert i3[0]/i1[1] > F(17,50)
    margins = []
    for j in range(34,42):
        lower, upper = F(j,100), F(j+1,100)
        constant = sum(F(size,81)*evaluate(row,lower) for size,row,_ in rows)
        curvature = sum(F(size,81)*evaluate(second,upper) for size,_,second in rows)
        norm = sum(F(size,81)*evaluate(row,upper)**2 for size,row,_ in rows)
        margins.append(floor + constant - F(2,9)*curvature - target - norm/high)
    assert min(margins) > 0
    print('Minimum of eight exact cell Schur margins:',min(margins))

    cosine = F(17,18)
    def rank_one(q):
        w = ((1 + 2*cosine*q)/3)**8
        total = ((1+2*q*q)/3)**4
        return w,total
    w, total = rank_one(F(21,50))
    w1, total1 = rank_one(F(1))
    assert total1/w1 < total/w
    margin = floor - target + w*high/(high+total-w)
    assert margin > 0
    print('Rank-one Schur margin on [21/50,1]:',margin)
    print('Charged constant upper bound at z <= 3:',upper_trial)
    print('Every flat holonomy and every Bloch fiber passes 1/72 at z >= 4.')


if __name__ == '__main__':
    certify()
