"""Exact spatial filter moments, error powers, and thermal band inequalities."""

from fractions import Fraction as F
from itertools import product
from math import factorial, prod


def check_filters(radius):
    side = 2 * radius + 1
    points = range(-2 * radius, 2 * radius + 1)
    low_square = F(0)
    low_absolute = F(0)
    moments = {(i, j, k): 0 for i, j, k in product(range(4), repeat=3)
               if i + j + k <= 3}
    # All weights use side**6 as their common denominator.
    for x, y, z in product(points, repeat=3):
        displacement = x, y, z
        cube = int(max(map(abs, displacement)) <= radius) * side**3
        convolution = prod(side - abs(value) for value in displacement)
        low = 2 * cube - convolution
        high = int(displacement == (0, 0, 0)) * side**6 - low
        low_square += low**2
        low_absolute += abs(low)
        for i, j, k in moments:
            moments[i, j, k] += high * x**i * y**j * z**k
    assert all(value == 0 for value in moments.values())
    assert low_absolute <= 3 * side**6
    assert low_square <= 9 * side**9


def check_powers():
    # Powers of delta_0=beta**(-1/2), H=delta_0**(-1/6).
    a = F(1, 6)
    assert 3*a == 1 - 3*a == F(1, 2)
    assert 1 - 2*a > F(1, 2) and F(2, 3) > F(1, 2)
    kernel_errors = 1-4*a, F(2, 3)-a, 1-3*a, F(3, 2)-4*a
    assert min(kernel_errors) > F(1, 4)
    assert F(1, 4)/2 == F(1, 8)
    assert F(1, 8)/8 == F(1, 64) and F(1, 8)/4 == F(1, 32)

    # R, L and m have respective beta powers 1/40, 1/10 and -1/10
    # on the boundary of the positive-mass range; its logarithms are in (2).
    r, cut = F(1, 40), F(1, 10)
    assert 8*r + 3*cut == F(1, 2)
    assert max(5*r-F(1, 3), 5*r+2*cut-F(1, 2),
               8*r-F(1, 3)-3*r, 8*r-F(1, 3)-4*r+cut,
               8*r-F(1, 2)-r, 8*r-F(1, 2)-4*r+3*cut) < 0


def clock_matrix(s):
    return s**-4, s**-6/2, 35*s**-8/64


def positive_difference(scale, left, right):
    x, y, z = (scale * a - b for a, b in zip(left, right))
    assert x > 0 and x*z - y*y > 0
    return x*z - y*y


def check_bands():
    central = clock_matrix(F(1))
    x, y, z = central
    assert x*z - y*y == F(19, 64)
    positive_difference(F(1, 16), central, clock_matrix(F(8)))
    positive_difference(1024, central, clock_matrix(F(1, 2)))
    # exp(7/8) < e < 3 and the positive Taylor sum bounds exp(16) below.
    exp16_lower = sum(F(16**j, factorial(j)) for j in range(10))
    assert F(3, 16) + 1024/exp16_lower < F(1, 2)
    assert 8 + 8 + 1 == 17


if __name__ == "__main__":
    for radius in (1, 2, 4):
        check_filters(radius)
    check_powers()
    check_bands()
    print("PASS: 20 cancelled spatial moments at each of three radii, "
          "filter norm bounds, both clock ranges and the two-spin band inequalities")
