"""Exact directional moments of the three-dimensional density correction."""

from fractions import Fraction as Q
from math import factorial, prod


def one_coordinate(n):
    if n % 2:
        return 0
    return 6 ** (n // 2) * prod(range(1, n, 2))


def radial_moment(n, k):
    """Gaussian integral of x_1**n |x|**(2*k), covariance 6 I."""
    total = 0
    for i in range(k + 1):
        for j in range(k - i + 1):
            l = k - i - j
            multiplicity = factorial(k) // (factorial(i) * factorial(j) * factorial(l))
            total += multiplicity * one_coordinate(n + 2 * i) * one_coordinate(2 * j) * one_coordinate(2 * l)
    return total


def main():
    for n, first, second in ((0, 0, 0), (2, 2, 0), (4, 72, 24)):
        laplacian = Q(radial_moment(n, 1), 36) - Q(radial_moment(n, 0), 2)
        bilaplacian = Q(radial_moment(n, 2), 1296) - Q(5, 108) * radial_moment(n, 1) + Q(5, 12) * radial_moment(n, 0)
        assert (laplacian, bilaplacian) == (first, second)
    coefficient = Q(1)
    cumulants = []
    for k in range(1, 5):
        coefficient *= (Q(1, 2) - k + 1) / k
        cumulants.append(6 * (-1) ** (k + 1) * factorial(2 * k) * abs(coefficient))
    assert cumulants == [6, -18, 270, -9450]
    assert Q(11, 20) ** 2 < Q(1, 3) and Q(2, 3) > Q(3, 4) ** 2
    print('Gaussian mass, second and fourth directional moments, four cumulants and the analytic disk passed')


if __name__ == '__main__':
    main()
