"""Exact checks of the centered interpolation, filter powers and band margins."""
from fractions import Fraction as F
from math import prod

from check_full_spatial_ward_mass import check_bands


def check_centered_interpolation(count, spacing):
    positive = [(2*i-1)*spacing for i in range(1, count+1)]
    nodes = sorted(positive + [-a for a in positive])
    omega_zero = prod(nodes)
    omega_one = prod(1-a for a in nodes)
    costs = []
    for a in nodes:
        derivative = prod(a-b for b in nodes if b != a)
        assert abs(F(omega_zero, derivative)) <= 2*spacing
        costs.append(F(omega_one, (1-a*a)*derivative))
    assert sum(map(abs, costs)) <= F(7, spacing)
    for degree in range(2*count):
        centered = F(1-(-1)**degree, 2)
        assert sum(c*a**degree for a,c in zip(nodes,costs,strict=True)) == centered


def filter_exponents(radius):
    low_square = [3*radius, F(1,3), F(1,2)-2*radius, F(1,2)-3*radius]
    high = [F(1,2)-3*radius, F(1,2)-4*radius, F(1,3)-radius,
            F(1,2)-3*radius, F(3,4)-4*radius]
    return min(low_square)/2, min(high)


def verify():
    for count in (1,2,3,8,18):
        for spacing in (2,3,9):
            check_centered_interpolation(count, spacing)
    assert filter_exponents(F(1,14)) == (F(3,28), F(3,14))
    assert 4*F(3,112) == 2*F(3,56) == F(3,28)
    low, high = filter_exponents(F(5,61))
    clock = F(3,122)
    assert 5*clock == low and 7*clock == high and 7*clock < 2*low
    assert 1-7*F(3,61)-F(40,61) == -5*F(3,61)+F(15,61) == 0
    assert F(1,60) < clock < F(1,32)
    assert 8*2*F(1,64) == F(1,4)
    assert F(336,32) == F(21,2)
    slope = F(3,4)
    assert slope*F(1,3) == (slope/2)*F(2,3)
    assert 4*slope**2 == F(9,4) and 12*slope == 9
    check_bands()


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable certificate assertions')
    verify()
    print('PASS centered cardinal moments, filter powers, two-plane bands and Ward quotient')
