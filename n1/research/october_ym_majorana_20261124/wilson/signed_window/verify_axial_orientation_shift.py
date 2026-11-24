"""Exact Fourier coefficients of the first two separated Wilson insertions."""
from fractions import Fraction
from itertools import product
from math import factorial, prod


def derivative(orders, point, logarithm=False):
    """Differentiate pi^2 times the radial Green or biharmonic Green function."""
    square = sum(coordinate**2 for coordinate in point)
    total = Fraction()
    for pairs in product(*(range(order // 2 + 1) for order in orders)):
        degree = sum(orders) - sum(pairs)
        if logarithm:
            assert degree > 0
            radial = Fraction((-1)**degree * factorial(degree-1), 16 * square**degree)
        else:
            radial = Fraction((-1)**degree * factorial(degree), 4 * square**(degree+1))
        singles = [a-2*k for a,k in zip(orders,pairs)]
        multiplicity = prod(Fraction(factorial(a)*(2*x)**s, factorial(k)*factorial(s))
                            for a,k,s,x in zip(orders,pairs,singles,point))
        total += radial * multiplicity
    return total


def entry(point, *terms, logarithm=False):
    orders = [0]*4
    for direction, count in terms:
        orders[direction] += count
    return derivative(orders, point, logarithm)


def wilson_vector(point, i):
    axes = range(4)
    first = -sum(entry(point,(i,1),(j,4)) for j in axes)/8
    second = -sum(entry(point,(i,1),(j,6)) for j in axes)/48
    second -= sum(entry(point,(i,1),(j,4),(k,4),logarithm=True)
                  for j in axes for k in axes)/24
    second -= sum(entry(point,(i,3),(j,4)) for j in axes)/48
    return first,second


expected_second = (5328, 306, Fraction(1168, 27))
for active in (1,2,3):
    ray = tuple(int(i < active) for i in range(4))
    free = -entry(ray,(0,1))
    first,second = wilson_vector(ray,0)
    print(active, free, first/free, second/free)
    assert first/free == Fraction(72*(2-active), active**3)
    assert second/free == expected_second[active-1]
