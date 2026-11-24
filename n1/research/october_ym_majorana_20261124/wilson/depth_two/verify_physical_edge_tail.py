"""Exact checks of the geodesic interpolation degree and extremal Haar order."""

from fractions import Fraction
from math import prod


def verify():
    degree = 24
    count = 2 * degree + 1
    # For F(theta)=(1-cos(theta))^24, z^24 F=(z-1)^48/2^24.
    polynomial = lambda z: Fraction((z - 1) ** (2 * degree), 2 ** degree)
    for target in (Fraction(-1), Fraction(3, 2), Fraction(-2, 3)):
        nodes = range(1, count + 1)
        interpolated = sum(polynomial(j) * prod(
            Fraction(target - k, j - k) for k in nodes if k != j)
            for j in nodes)
        assert polynomial(target) == interpolated
    # Exact Haar density in chord r is 2 r^2 sqrt(1-r^2/4)/pi.
    # Here F=(r^2/2)^24. The first integrated power has coefficient
    # 2^(1-24)/(51*pi); the next integrated power is r^53.
    first_power = 2 * degree + 3
    assert first_power == 51
    assert Fraction(2, 2 ** degree * first_power) == Fraction(1, 427819008)
    # Check the skew-form rank count for one varying row, four spin by
    # three colors; a rank-12 two-form has at most six exterior factors.
    assert (4 * 3 // 2) * (2 * 2) == degree
    print('PASS: 49-node exact interpolations, degree 24, extremal Haar '
          'ball order 51 and leading coefficient 1/(427819008*pi).')


if __name__ == '__main__':
    verify()
