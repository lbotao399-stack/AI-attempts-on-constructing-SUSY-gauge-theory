"""Exact counts and a strict rational witness for the physical flat-entropy bound."""

from fractions import Fraction
from math import factorial, prod


def returns(half_length):
    count = 0
    for first in range(half_length + 1):
        for second in range(half_length - first + 1):
            for third in range(half_length - first - second + 1):
                fourth = half_length - first - second - third
                divisor = prod(factorial(i) ** 2 for i in (first, second, third, fourth))
                count += factorial(2 * half_length) // divisor
    return count


def main():
    counts = [returns(j) for j in range(1, 6)]
    assert counts == [8, 168, 5120, 190120, 7939008]
    entropy_reduction = sum(
        Fraction(count, 2 * j * 8 ** (2 * j)) for j, count in enumerate(counts, 1)
    )
    t = Fraction(13, 37)
    lower_log = 2 * sum(t ** (2 * j + 1) / (2 * j + 1) for j in range(5))
    margin = 3 * lower_log + entropy_reduction - Fraction(57, 25)
    assert margin > 0
    print("Four-dimensional closed-walk counts:", *counts)
    print("Lower bound on the negative exponent at u=12/25:", margin)
    print("Necessary physical coefficient: liminf(-m/g^2) > 3/25")


if __name__ == "__main__":
    main()
