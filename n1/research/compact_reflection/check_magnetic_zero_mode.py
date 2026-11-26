"""Exact reduced-matrix arithmetic for the separated magnetic test."""

from fractions import Fraction
from itertools import combinations, permutations


def determinant3(rows):
    first, second, third = rows
    return sum(
        first[i] * (second[(i+1) % 3] * third[(i+2) % 3]
                    - second[(i+2) % 3] * third[(i+1) % 3])
        for i in range(3)
    )


def check_minors():
    # Check the four-row Pfaffian weight and its exchangeable minor ratios
    # on a nonsingular integer array with four unequal minor weights.
    rows = ((2, 3, 2), (1, 0, 0), (0, 2, 0), (0, 0, 3))
    gram = [[sum(row[i] * row[j] for row in rows) for j in range(3)]
            for i in range(3)]
    full = determinant3(gram)
    minor_weights = [determinant3(triple) ** 2 for triple in combinations(rows, 3)]
    assert len(set(minor_weights)) == 4 and sum(minor_weights) == full
    ratios = [Fraction(determinant3(order[1:]) ** 2, full) for order in permutations(rows)]
    averaged_ratio = sum(ratios) / len(ratios)
    assert averaged_ratio == Fraction(1, 4)
    # Homogeneity gives mean reduced action 18/4 and six equivalent planes.
    two_plane_mean = 2 * (2 * Fraction(18, 4) / 6)
    constant_electric_square = two_plane_mean + 2 * averaged_ratio
    assert (two_plane_mean, constant_electric_square) == (3, Fraction(7, 2))
    assert two_plane_mean - constant_electric_square == -Fraction(1, 2)
    print("Exchangeable minor ratio and exact reflected coefficient:", averaged_ratio,
          two_plane_mean - constant_electric_square)


def check():
    spatial_diagonal = (Fraction(1), Fraction(1), Fraction(1, 10))
    squares = [value * value for value in spatial_diagonal]
    variances = [1 / (sum(squares) - value) for value in squares]
    weights = [1 / value for value in squares]
    normalization = 1 + sum(
        weight * variance for weight, variance in zip(weights, variances)
    )
    third_second_moment = (
        variances[2] + 2 * weights[2] * variances[2] ** 2 / normalization
    )
    magnetic_norm_squared = squares[0] * squares[2]
    margin = magnetic_norm_squared * (squares[0] * third_second_moment - 1)
    assert third_second_moment == Fraction(15451, 10702)
    assert margin == Fraction(4749, 1070200)
    print("Conditional temporal second moment:", third_second_moment)
    print("Conditional excess over the unit Gaussian term:", margin)


if __name__ == "__main__":
    check()
    check_minors()
