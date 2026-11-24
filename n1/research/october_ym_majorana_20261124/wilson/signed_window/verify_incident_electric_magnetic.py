"""Exact finite Fourier and SU(2) degree checks for the incident Wilson test."""

from fractions import Fraction
from itertools import product


def covariance(cosines):
    side = len(cosines)
    diagonal = Fraction()
    mixed = Fraction()
    for indices in product(range(side), repeat=4):
        diffs = [1 - cosines[i] for i in indices]
        laplacian = 2 * sum(diffs)
        if laplacian:
            diagonal += Fraction(2 * (diffs[1] + diffs[2]), laplacian)
            mixed -= Fraction(diffs[0] * diffs[2], laplacian)
    return diagonal / side**4, mixed / side**4


def character_product(left_dimension, right_dimension):
    return range(
        abs(left_dimension - right_dimension) + 1,
        left_dimension + right_dimension,
        2,
    )


def main():
    for cosines in (
        [1, -1],
        [1, Fraction(-1, 2), Fraction(-1, 2)],
        [1, 0, -1, 0],
        [1, Fraction(1, 2), Fraction(-1, 2), -1,
         Fraction(-1, 2), Fraction(1, 2)],
    ):
        side = len(cosines)
        diagonal, mixed = covariance(cosines)
        assert diagonal == (1 - Fraction(1, side**4)) / 2
        assert mixed <= -Fraction(1, 16)
        assert diagonal**2 - mixed**2 > 0
        print(f"side {side}: diagonal {diagonal}, mixed {mixed}")
    for width in range(1, 21):
        for input_dimension in range(1, 101):
            for multiplier in range(1, width + 1):
                for output_dimension in character_product(input_dimension, multiplier):
                    assert abs(output_dimension - input_dimension) < width
                    assert abs((input_dimension - 1) // width
                               - (output_dimension - 1) // width) <= 1
    print("All finite covariance and Clebsch–Gordan interval checks passed.")


if __name__ == "__main__":
    main()
