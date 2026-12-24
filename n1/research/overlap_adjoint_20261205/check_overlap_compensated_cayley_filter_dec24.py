"""Exact finite replay of the compensated smooth filter and labeled marks."""

from itertools import combinations, product
from math import comb, prod

from sympy import Matrix, Rational, diag, eye, kronecker_product, sqrt, zeros


def pfaffian(matrix):
    if not matrix.rows:
        return 1
    value = 0
    for column in range(1, matrix.rows):
        if matrix[0, column]:
            retained = [i for i in range(1, matrix.rows) if i != column]
            value += (-1)**(column + 1) * matrix[0, column] * pfaffian(matrix.extract(retained, retained))
    return value


def quartet(slope):
    return kronecker_product(Matrix([[1, slope], [-slope, 1]]), eye(2)) / (1 + slope**2)


def centered_coefficients(fine, rows, charge):
    values = {}
    first_pair, second_pair = diag(1, 1, 0, 0), diag(0, 0, 1, 1)
    for first, second in product((0, 1), repeat=2):
        lifted = fine + rows.H * (first * first_pair + second * second_pair) * rows
        assert (charge * lifted).T == -charge * lifted
        values[first, second] = pfaffian(charge * lifted) * Rational(1, 2**(first + second))
    constant = values[0, 0]
    return (constant, 2 * (values[1, 0] - constant), 2 * (values[0, 1] - constant),
            4 * (values[1, 1] - values[1, 0] - values[0, 1] + constant))


def filter_checks():
    checks = 0
    two_plane = Matrix([[0, 1], [-1, 0]])
    charge = diag(-two_plane, two_plane, -two_plane, two_plane)
    for first, second, weight, height in product(
        (zeros(4), quartet(2), quartet(700)), (zeros(4), quartet(3)),
        (Rational(0), Rational(3, 5), Rational(1)), (Rational(1, 5), Rational(2)),
    ):
        other = {0: 1, Rational(3, 5): Rational(4, 5), 1: 0}[weight]
        rows = Matrix.hstack(other * eye(4), weight * eye(4))
        fine = diag(first, second)
        unit = eye(8)
        filt = (unit + fine.H * fine / height**2).inv()
        bridge = filt + (unit - filt) * fine
        comparison = fine * bridge.inv()
        assert comparison + comparison.H == 2 * comparison.H * comparison
        assert fine.nullspace() == comparison.nullspace()
        old = centered_coefficients(fine, rows, charge)
        remade = centered_coefficients(comparison, rows, charge)
        divisor = sqrt(1 / bridge.det())
        trial = tuple(value / divisor for value in remade)
        assert all(value >= 0 for value in old + trial)
        assert old[0] == trial[0]
        assert old[1:3] == trial[1:3] == (0, 0)
        if fine.det() == 0:
            assert old[3] == trial[3]
        for strength in (Rational(1, 10), Rational(1, 4), Rational(1, 2)):
            scaled_old = old[3] * strength**2
            scaled_trial = trial[3] * strength**2
            error = strength / (2 * height)
            assert abs(sqrt(scaled_old) - sqrt(scaled_trial)) <= sqrt(old[0]) * error
            old_top = old[0] + scaled_old
            trial_top = trial[0] + scaled_trial
            cap = (1 + error)**2
            assert old_top / cap <= trial_top <= old_top * cap
            checks += 1
    return checks


def subset_checks():
    checks = 0
    for rank in range(1, 9):
        amplitudes = [Rational(j, rank) for j in range(rank)]
        for degree in range(rank + 1):
            lists = list(combinations(range(rank), degree))
            for retained in range(degree + 1):
                mixed_sum = sum(
                    sum(prod(amplitudes[i] for i in group) for group in combinations(indices, retained))**2
                    for indices in lists
                )
                elementary = sum(prod(amplitudes[i] for i in indices)**2
                                 for indices in combinations(range(rank), retained))
                assert mixed_sum <= comb(degree, retained) * comb(rank - retained, degree - retained) * elementary
                checks += 1
    return checks


if __name__ == "__main__":
    print(f"PASS {filter_checks() + subset_checks()} exact smooth-filter and coefficient cases")
