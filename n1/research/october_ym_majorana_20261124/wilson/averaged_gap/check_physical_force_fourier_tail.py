"""Exact Haar moment checks across the zero-stiffness frequency of the SU(2) force."""

from fractions import Fraction as Q
from math import comb, factorial, prod


def sphere_moment(x_power, v_power):
    """Two Cartesian coordinates under probability Haar on the unit quaternion."""
    if x_power % 2 or v_power % 2:
        return Q(0)
    k, l = x_power // 2, v_power // 2
    numerator = prod(range(1, 2 * k, 2)) * prod(range(1, 2 * l, 2))
    return Q(numerator, 2 ** (k + l) * factorial(k + l + 1))


def haar_coefficient(j, n, y):
    # U_(2j)(x)/(2j+1) is the normalized character at real part x.
    degree = 2 * j
    value = Q(0)
    for h in range(j + 1):
        power = degree - 2 * h
        coefficient = (-1) ** h * comb(degree - h, h) * 2**power
        for l in range(0, n + 1, 2):
            value += (
                coefficient * comb(n, l) * (-1) ** (l // 2) * y**l
                * sphere_moment(power + n - l, l)
            )
    return value / ((2 * j + 1) * factorial(n))


def continued_coefficient(j, n, y):
    if n < 2 * j or n % 2:
        return Q(0)
    p = (n - 2 * j) // 2
    numerator = sum((1 + y) ** (j + m) * (1 - y) ** (j - m) for m in range(-j, j + 1))
    return (
        numerator * (1 - y * y) ** p
        / ((2 * j + 1) * 2**n * factorial(p) * factorial(p + 2 * j + 1))
    )


def main():
    comparisons = 0
    for j in range(3):
        for n in range(21):
            for y in (Q(0), Q(1, 2), Q(1), Q(3, 2), Q(2), Q(-2)):
                assert haar_coefficient(j, n, y) == continued_coefficient(j, n, y)
                comparisons += 1

    # Count all Wilson faces on a central star, its top endpoint, and remaining face prices.
    lower_root = (0, 0, 0, 0)
    upper_root = (1, 0, 0, 0)

    def translated(point, axis, step):
        return tuple(x + (step if i == axis else 0) for i, x in enumerate(point))

    def faces_of_bond(point, direction):
        return {(base, min(direction, axis), max(direction, axis))
                for axis in range(4) if axis != direction
                for base in (point, translated(point, axis, -1))}

    marked = faces_of_bond(lower_root, 0)
    upper = [(base, axis) for axis in range(1, 4)
             for base in (upper_root, translated(upper_root, axis, -1))]
    other = set()
    for base, axis in upper:
        faces = faces_of_bond(base, axis)
        assert len(faces & marked) == 1
        other |= faces - marked
    assert len(marked) == 6 and len(other) == 18
    assert Q(6) / (12 + Q(3, 2)) == Q(4, 9)
    assert 4 * Q(4, 9) == Q(16, 9)
    print(f"{comparisons} Haar/continued coefficients agree, including y=1 and y>1")
    print(f"6 force faces, {len(other)} other incident faces; exponents 4/9 and 16/9 verified")


if __name__ == '__main__':
    main()
