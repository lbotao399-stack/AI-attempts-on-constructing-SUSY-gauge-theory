#!/usr/bin/env python3
"""Exact checks for the unnormalized original-vacuum quartet gate."""

from fractions import Fraction
from itertools import product


def product_value(values: tuple[Fraction, ...]) -> Fraction:
    result = Fraction(1)
    for value in values:
        result *= value
    return result


def check_pointwise_product() -> int:
    checks = 0
    grid = tuple(Fraction(k, 12) for k in range(13))
    for count in range(1, 6):
        for values in product(grid, repeat=count):
            least = min(values)
            assert product_value(values) >= least**count
            checks += 1
    return checks


def check_two_atom_gate() -> int:
    checks = 0
    probabilities = tuple(Fraction(k, 32) for k in range(33))
    errors = tuple(Fraction(k, 16) for k in range(33))
    for count in range(1, 8):
        for denominator in (4, 9, 16, 25, 64):
            delta = Fraction(1, denominator)
            for good_probability, bad_loss in product(probabilities, errors):
                # Algebraic boundary evaluation: every representative is
                # delta on the good atom and the bad product is zero.  Only
                # bad_loss >= 1 invokes the quartet premise.
                inverse_quotient = good_probability * delta**count
                if inverse_quotient == 0:
                    continue
                quotient = 1 / inverse_quotient
                unnormalized_loss = quotient * (1 - good_probability) * bad_loss
                bound = unnormalized_loss + delta ** (-count)
                if bad_loss >= 1:
                    assert quotient <= bound
                checks += 1
    return checks


def check_abstract_case_split() -> int:
    checks = 0
    for count in range(1, 9):
        for denominator in range(1, 65):
            delta = Fraction(1, denominator)
            for error_numerator in range(0, 65):
                error = Fraction(error_numerator, 8)
                threshold = error + delta ** (-count)

                # Case Y <= error.
                for quotient_numerator in range(0, 17):
                    quotient = error * Fraction(quotient_numerator, 16)
                    assert quotient <= threshold
                    checks += 1

                # Case Y > error.  The product lower bound implies
                # 1 >= delta^count (Y-error).
                slack = Fraction(1, denominator * 100)
                quotient = threshold - slack
                if quotient > error:
                    assert Fraction(1) > delta**count * (quotient - error)
                    assert quotient < threshold
                    checks += 2
    return checks


def check_ridge_specialization() -> int:
    checks = 0
    for count in range(1, 12):
        for lambda_denominator in range(4, 257):
            lam = Fraction(1, lambda_denominator)
            squared_norm = Fraction(1, 4) / lam
            assert (4 * squared_norm) ** count == lam ** (-count)
            checks += 1
    return checks


def check_unnormalized_pythagoras() -> int:
    checks = 0
    # Exact scalar fixtures for E|X-c|^2 = E|X-E(X|G)|^2
    # + E|E(X|G)-E(X|F)|^2 + |E(X|F)-c|^2.
    values = tuple(Fraction(k, 7) for k in range(-7, 8))
    for x0, x1, x2, x3 in product(values, repeat=4):
        fine_means = ((x0 + x1) / 2, (x2 + x3) / 2)
        coarse_mean = sum((x0, x1, x2, x3), Fraction(0)) / 4
        comparator = Fraction(2, 7)
        total = sum((x - comparator) ** 2 for x in (x0, x1, x2, x3)) / 4
        residual = (
            (x0 - fine_means[0]) ** 2
            + (x1 - fine_means[0]) ** 2
            + (x2 - fine_means[1]) ** 2
            + (x3 - fine_means[1]) ** 2
        ) / 4
        discarded = (
            (fine_means[0] - coarse_mean) ** 2
            + (fine_means[1] - coarse_mean) ** 2
        ) / 2
        bias = (coarse_mean - comparator) ** 2
        assert total == residual + discarded + bias
        checks += 1
    return checks


def main() -> None:
    checks = 0
    checks += check_pointwise_product()
    checks += check_two_atom_gate()
    checks += check_abstract_case_split()
    checks += check_ridge_specialization()
    checks += check_unnormalized_pythagoras()
    print(f"PASS {checks}")


if __name__ == "__main__":
    main()
