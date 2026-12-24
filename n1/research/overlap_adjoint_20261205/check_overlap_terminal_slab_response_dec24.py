"""Replay finite algebra for the massless terminal-top slab response."""

from fractions import Fraction
from itertools import product


def check_log_series():
    checks = 0
    for denominator in range(2, 18):
        for numerator in range(1, denominator):
            u = Fraction(numerator, denominator)
            assert 1 - u <= 1 - u**3 <= 3 * (1 - u)
            for terms in (1, 2, 5, 10):
                left = sum(u ** (3 * j) / j for j in range(1, terms + 1))
                right = 3 * sum(u**j / j for j in range(3, 3 * terms + 1))
                assert left <= right
                checks += 1
    return checks


def check_rank_algebra():
    from sympy import I, Matrix, Rational, conjugate, diag, eye, simplify, zeros

    gamma = diag(1, -1, 1, -1)
    shift = Matrix([[1, 0, 1, 0], [0, 0, 0, 0], [1, 0, 1, 0], [0, 0, 0, 0]]) / 2
    checks = 0
    # One chiral block can vanish exactly while the other remains dispersive.
    for slope, z, t in product((0, 1, 3), (Rational(1, 12), Rational(1, 3)), (0, 1)):
        block = Matrix([[1, slope], [-slope, 1]]) / (1 + slope**2)
        for other in (zeros(2), eye(2) / 1):
            fine = diag(other, block)
            hermitian = gamma * fine
            assert hermitian.H == hermitian
            assert hermitian**2 == fine.H * fine
            t_shift = z * t
            determinant = (fine + t_shift * shift).det()
            comparator = (hermitian**2 + z**2 * eye(4)).det()
            assert determinant * conjugate(determinant) <= (1 + t_shift / z) ** 2 * comparator
            base_resolvent = z * (hermitian - I * z * eye(4)).inv()
            shifted = z * (hermitian + t_shift * gamma * shift - I * z * eye(4)).inv()
            difference = shifted - base_resolvent
            assert difference.rank() <= 1
            assert simplify((difference.H * difference).trace()) <= 4
            checks += 1
    return checks


def check_wrapped_coverage():
    checks = 0
    for extent in range(2, 53):
        for width in range(1, extent + 1):
            for length in {1, width, max(1, width // 2)}:
                visits = [0] * extent
                for start in range(extent):
                    sites = {(start + offset) % extent for offset in range(-2 * width, length + 2 * width)}
                    for site in sites:
                        visits[site] += 1
                assert visits == [min(extent, length + 4 * width)] * extent
                assert max(visits) <= 5 * width
                checks += 1
    return checks


def check_variance_and_powers():
    # Two exterior conditional laws and one coarser law, in exact mass units.
    weights = ((Fraction(1, 6), Fraction(1, 3)), (Fraction(1, 8), Fraction(3, 8)))
    values = ((-3, 2), (1, 7))
    group_weights = tuple(map(sum, weights))
    means = tuple(sum(w * x for w, x in zip(group, row)) / total
                  for group, row, total in zip(weights, values, group_weights))
    coarse_mean = sum(total * mean for total, mean in zip(group_weights, means))
    predictor = Fraction(2, 7)
    conditional_cost = sum(w * (x - mean)**2 for group, row, mean in zip(weights, values, means)
                           for w, x in zip(group, row))
    iid_cost = sum(w * v * (x - y)**2 / (2 * total)
                   for group, row, total in zip(weights, values, group_weights)
                   for (w, x), (v, y) in product(zip(group, row), repeat=2))
    assert iid_cost == conditional_cost
    discarded_cost = sum(total * (mean - coarse_mean)**2 for total, mean in zip(group_weights, means))
    prediction_cost = sum(w * (x - predictor)**2 for group, row in zip(weights, values)
                          for w, x in zip(group, row))
    assert discarded_cost > 0
    assert prediction_cost == conditional_cost + discarded_cost + (coarse_mean - predictor)**2
    assert Fraction(19, 25) - 3 == -Fraction(56, 25)
    assert -Fraction(56, 25) / 2 + 1 == -Fraction(3, 25)
    return 5


if __name__ == "__main__":
    counts = (check_log_series(), check_rank_algebra(), check_wrapped_coverage(), check_variance_and_powers())
    print(f"{sum(counts)} finite checks passed (log series, rank, coverage, variance and exponents: {counts})")
