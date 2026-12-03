"""Exact finite checks for the disk and thermal estimates in gauge_comparison.md."""

from fractions import Fraction
from functools import cache
from itertools import combinations
from random import Random


IDENTITY = (Fraction(1), Fraction(0), Fraction(0), Fraction(0))
ORIGIN = (0, 0, 0, 0)

# Signed steps use axes 1 through 4. These monotone words realize the four
# columns of the integral matrix 3R for the single ternary spin generator.
SIDES = (
    (1, 3, 3, 4, 4),
    (2, 2, 2),
    (-1, -1, -3, 4, 4),
    (1, 1, -3, -3, 4),
)


def multiply(left, right):
    a, b, c, d = left
    e, f, g, h = right
    return (
        a * e - b * f - c * g - d * h,
        a * f + b * e + c * h - d * g,
        a * g - b * h + c * e + d * f,
        a * h + b * g - c * f + d * e,
    )


def conjugate(quaternion):
    a, b, c, d = quaternion
    return a, -b, -c, -d


@cache
def link(site, axis):
    # Stereographic coordinates give an exact rational unit quaternion.
    random = Random(str((site, axis)))
    x, y, z = (random.randrange(-3, 4) for _ in range(3))
    n = 53
    radius_squared = x * x + y * y + z * z
    denominator = n * n + radius_squared
    numerators = (n * n - radius_squared, 2 * n * x, 2 * n * y, 2 * n * z)
    return tuple(Fraction(value, denominator) for value in numerators)


def shift(site, step):
    destination = list(site)
    destination[abs(step) - 1] += 1 if step > 0 else -1
    return tuple(destination)


def transport(site, steps):
    result = IDENTITY
    for step in steps:
        destination = shift(site, step)
        if step > 0:
            bond = link(site, step - 1)
        else:
            bond = conjugate(link(destination, -step - 1))
        result = multiply(result, bond)
        site = destination
    return result, site


def inverse_path(steps):
    return tuple(-step for step in reversed(steps))


def check_disks():
    first = link(ORIGIN, 0)
    second = link(ORIGIN, 1)
    assert multiply(first, second) != multiply(second, first)

    number = 0
    for horizontal, vertical in combinations(SIDES, 2):
        boundary = horizontal + vertical + inverse_path(horizontal) + inverse_path(vertical)
        holonomy, end = transport(ORIGIN, boundary)
        assert end == ORIGIN
        assert sum(value * value for value in holonomy) == 1

        area = 0
        combined_defect = Fraction(0)
        for i, step in enumerate(horizontal):
            for j, other_step in enumerate(vertical):
                _, vertex = transport(ORIGIN, horizontal[:i] + vertical[:j])
                cell, end = transport(vertex, (step, other_step, -step, -other_step))
                assert end == vertex
                if abs(step) == abs(other_step):
                    assert cell == IDENTITY
                else:
                    area += 1
                    combined_defect += 1 - cell[0]

        # The first quaternion coordinate is half the fundamental trace.
        assert 0 < 1 - holonomy[0] <= area * combined_defect
        number += 1
    return number


def check_thermal_gaps():
    # In two dimensions, pair the symmetric off-diagonal entries of a
    # Hermitian insertion, using exact transfer eigenvalues 2 and 3.
    number = 0
    for period in range(2, 12):
        for gap in range(period + 1):
            paired = 2 ** (period - gap) * 3**gap + 3 ** (period - gap) * 2**gap
            assert paired <= 2**period + 3**period
            number += 1
    return number


if __name__ == "__main__":
    print(f"Verified {check_disks()} noncommuting rational SU(2) path disks.")
    print(f"Verified {check_thermal_gaps()} exact two-level thermal gap inequalities.")
