"""Exact angle arithmetic and charge cancellation for the grouped history."""

from fractions import Fraction
from math import cos, pi, sin


def multiply(a, b):
    """Product in Z[w] with w**2 + w + 1 = 0."""
    a0, a1 = a
    b0, b1 = b
    return a0 * b0 - a1 * b1, a0 * b1 + a1 * b0 - a1 * b1


def check_witness(depth):
    side = 3 ** depth
    # Angles are measured in units of 2 pi.
    angles = [Fraction(3 ** j - 1, side - 3) for j in range(depth)]
    assert angles[0] == 0
    assert angles[-1] == Fraction(1, 3)
    assert all(b - 3 * a == Fraction(2, side - 3)
               for a, b in zip(angles, angles[1:]))

    for charge_phase in ((0, 1), (-1, -1)):
        phase_squared = multiply(charge_phase, charge_phase)
        assert (1 + charge_phase[0] + phase_squared[0],
                charge_phase[1] + phase_squared[1]) == (0, 0)

    discrepancy = 2 * sin(pi / (side - 3))
    assert discrepancy <= 2 * pi / (side - 3)
    assert 6.28 < side * discrepancy <= 9.01
    gap = 2 * (1 - cos(pi / side))
    assert gap >= 4 / side ** 2
    print(f"k={depth:2}, L={side:6}, mismatch={discrepancy:.8g}, L*mismatch={side*discrepancy:.8f}")


if __name__ == "__main__":
    for degree in range(2, 11):
        check_witness(degree)
