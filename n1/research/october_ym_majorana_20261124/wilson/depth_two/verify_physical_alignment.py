"""Enumerate every depth-two forest weight and verify the entropy constants."""

from collections import Counter
from fractions import Fraction
from itertools import product


def main():
    weights = Counter()
    for target in product(range(3), repeat=4):
        x = [0] * 4
        length = sum(target)
        for direction, distance in enumerate(target):
            for _ in range(distance):
                weights[tuple(x), direction] += Fraction(length, 81)
                x[direction] += 1
        assert tuple(x) == target
    assert len(weights) == 80
    assert max(weights.values()) == 3
    assert sum(weights.values()) == Fraction(56, 3)
    assert 2 * (Fraction(1, 64) + Fraction(44, 10000)) < Fraction(1, 16)
    assert 16 * 3 * 2 * 14 == 1344
    assert 16 * 4 * sum(weights.values()) == Fraction(3584, 3)
    assert 4 * 48 == 192
    assert 2 * 1344 == 2688
    print('PASS: 81 exact paths and 80 weighted edges; maximum 3, '
          'total 56/3; trial-gap, entropy and mismatch constants.')


if __name__ == '__main__':
    main()
