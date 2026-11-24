"""Exact path and Haar-integral checks for the complex rough-fiber obstruction."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import factorial


def offset_path(offset):
    return tuple(axis for axis, count in enumerate(offset) for _ in range(count))


def main():
    # The positive coarse edge is along coordinate 0. Assign each of its
    # boundary-crossing fine edges a commuting transport with exponent
    # -1, 0 or +1 according to the transverse coordinate in direction 1.
    counts = Counter()
    for offset in product(range(3), repeat=4):
        position = [0, 0, 0, 0]
        exponent = 0
        boundary = 0
        steps = ([(axis, 1) for axis in offset_path(offset)]
                 + [(0, 1)] * 3
                 + [(axis, -1) for axis in reversed(offset_path(offset))])
        for axis, sign in steps:
            if sign == -1:
                position[axis] -= 1
            if axis == 0 and position[0] == 2:
                exponent += sign * (position[1] - 1)
                boundary += 1
            if sign == 1:
                position[axis] += 1
        assert position == [3, 0, 0, 0]
        assert boundary == 1
        counts[exponent] += 1
    assert counts == {-1: 27, 0: 27, 1: 27}
    # Z(4i) is alternating with strictly decreasing terms from n=1 on.
    partial = sum(Fraction((-4)**n, factorial(n) * factorial(n+1))
                  for n in range(5))
    assert partial == Fraction(-1, 45)
    assert Fraction(4, (1+1)*(1+2)) < 1
    print("PASS: 81 exact paths in three 27-path classes; "
          "Z(4i) < -1/45 < 0.")


if __name__ == "__main__":
    main()
