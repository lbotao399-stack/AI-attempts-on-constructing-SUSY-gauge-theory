"""Exact check of a singular original two-level W5 thermal history.

The color plane uses a basis at 120 degrees.  Rotation through 120
degrees is integral in this basis, so no floating point is involved.
"""

from fractions import Fraction
from itertools import product

DIMENSIONS = 4
TERMINAL_BLOCK = 9
INTERMEDIATE_BLOCK = 3
ZERO = (Fraction(0), Fraction(0))
COLOR = (Fraction(1), Fraction(0))


def add(left, right):
    return left[0] + right[0], left[1] + right[1]


def scale(value, coefficient):
    return value[0] * coefficient, value[1] * coefficient


def rotate(value, turns):
    a, b = value
    for _ in range(turns % 3):
        a, b = -b, a - b
    return a, b


def parity_frame(site):
    return (site[0] // INTERMEDIATE_BLOCK) % 3


def translate(site, direction):
    result = list(site)
    result[direction] = (result[direction] + 1) % TERMINAL_BLOCK
    return tuple(result)


def block_average(field, side, block):
    return {
        root: scale(
            sum_pair(
                field[tuple(block * root[axis] + offset[axis] for axis in range(DIMENSIONS))]
                for offset in product(range(block), repeat=DIMENSIONS)
            ),
            Fraction(1, block ** 2),
        )
        for root in product(range(side // block), repeat=DIMENSIONS)
    }


def sum_pair(values):
    total = ZERO
    for value in values:
        total = add(total, value)
    return total


def main():
    fine = {
        site: rotate(COLOR, parity_frame(site))
        for site in product(range(TERMINAL_BLOCK), repeat=DIMENSIONS)
    }
    for site, value in fine.items():
        for axis in range(DIMENSIONS):
            endpoint = translate(site, axis)
            delta = parity_frame(site) - parity_frame(endpoint)
            seam = axis == DIMENSIONS - 1 and site[axis] == TERMINAL_BLOCK - 1
            raw_transported = rotate(fine[endpoint], delta)
            if seam:
                raw_transported = scale(raw_transported, -1)  # Ad of the gauge holonomy
                raw_transported = scale(raw_transported, -1)  # physical thermal spin sign
            assert raw_transported == value

    q0 = block_average(fine, TERMINAL_BLOCK, INTERMEDIATE_BLOCK)
    for midpoint, value in q0.items():
        assert value == scale(rotate(COLOR, midpoint[0]), 9)
    q1q0 = block_average(q0, INTERMEDIATE_BLOCK, INTERMEDIATE_BLOCK)
    assert set(q1q0.values()) == {ZERO}

    # Physical intermediate coordinate is x1 = sqrt(3) * y1.  In
    # these scaled coordinates both precision equations are rational.
    y1 = {site: scale(value, Fraction(1, 3)) for site, value in q0.items()}
    q1y1 = block_average(y1, INTERMEDIATE_BLOCK, INTERMEDIATE_BLOCK)
    assert set(q1y1.values()) == {ZERO}
    assert all(add(q0[site], scale(value, -3)) == ZERO for site, value in y1.items())
    assert any(value != ZERO for value in fine.values())
    print("PASS 26244 covariant thermal shifts, two coisometries, exact joint zero mode")


if __name__ == "__main__":
    main()
