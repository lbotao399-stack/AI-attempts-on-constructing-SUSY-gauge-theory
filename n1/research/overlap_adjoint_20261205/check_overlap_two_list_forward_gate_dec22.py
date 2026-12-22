#!/usr/bin/env python3
"""Finite checks for overlap_two_list_forward_gate_dec22.md."""

from fractions import Fraction
from math import exp, log
from random import Random


def value(coefficients: list[int], t: Fraction) -> Fraction:
    return sum(Fraction(coefficient) * t**degree for degree, coefficient in enumerate(coefficients))


def check_two_lists(rng: Random) -> int:
    checks = 0
    for _ in range(16000):
        degree = rng.randrange(2, 15)
        fields: list[list[int]] = []
        for _field in range(rng.randrange(1, 9)):
            coefficients = [rng.randrange(0, 40) for _ in range(degree + 1)]
            if not any(coefficients):
                coefficients[rng.randrange(degree + 1)] = 1
            fields.append(coefficients)
        t = Fraction(rng.randrange(1, 30), rng.randrange(40, 120))
        z_t = sum(value(coefficients, t) for coefficients in fields)
        z_2t = sum(value(coefficients, 2 * t) for coefficients in fields)

        first = Fraction(0)
        second = Fraction(0)
        for coefficients in fields:
            field_weight = value(coefficients, t) / z_t
            probabilities = [
                Fraction(coefficient) * t**degree_index / value(coefficients, t)
                for degree_index, coefficient in enumerate(coefficients)
            ]
            tilted = sum(
                probability * (2**degree_index - 1)
                for degree_index, probability in enumerate(probabilities)
            )
            first += field_weight * tilted
            second += field_weight * tilted**2

        assert 1 + first == z_2t / z_t
        direct = sum(
            value(coefficients, t)
            * (value(coefficients, 2 * t) / value(coefficients, t) - 1) ** 2
            for coefficients in fields
        ) / z_t
        assert second == direct
        assert first**2 <= second
        assert float(z_2t / z_t) <= 1 + float(second) ** 0.5 + 2e-12
        checks += 4
    return checks


def check_constant() -> int:
    checks = 0
    for denominator in range(2, 10000):
        t = Fraction(1, denominator)
        r = (2 * (1 + t) / (1 + 2 * t)) ** 2
        coefficient = 2 * r / ((1 + t) * (r - 1))
        simplified = 8 * (1 + t) / (3 + 4 * t)
        assert coefficient == simplified
        assert Fraction(2) < coefficient <= Fraction(8, 3)
        checks += 2

    threshold = exp(Fraction(9, 32)) - 1
    assert abs((Fraction(8, 3) * log(1 + threshold)) - Fraction(3, 4)) < 2e-15
    assert 0.105 < threshold**2 < 0.107
    checks += 2
    return checks


def check_mixed_nonnull_null(rng: Random) -> int:
    checks = 0
    for _ in range(8000):
        n = rng.randrange(2, 10)
        t = Fraction(rng.randrange(1, 10), rng.randrange(100, 300))
        fields: list[list[int]] = []

        # Non-null fields in the paired chiral determinant form.
        for _field in range(rng.randrange(1, 5)):
            polynomial = [1]
            for _ in range(n):
                next_polynomial = [0] * (len(polynomial) + 1)
                for degree, coefficient in enumerate(polynomial):
                    next_polynomial[degree] += coefficient
                    next_polynomial[degree + 1] += coefficient
                polynomial = next_polynomial
            fields.append(polynomial)

        # Null fields begin at degree at least two.
        for _field in range(rng.randrange(1, 5)):
            polynomial = [0, 0] + [rng.randrange(0, 50) for _ in range(n - 1)]
            if not any(polynomial):
                polynomial[2] = 1
            fields.append(polynomial)

        z_t = sum(value(polynomial, t) for polynomial in fields)
        z_2t = sum(value(polynomial, 2 * t) for polynomial in fields)
        mean = sum(
            sum(
                Fraction(degree * coefficient) * t**degree
                for degree, coefficient in enumerate(polynomial)
            )
            for polynomial in fields
        ) / z_t
        bound = float(Fraction(n) * t / (1 + t)) + Fraction(8, 3) * log(float(z_2t / z_t))
        assert float(mean) <= bound + 2e-14
        checks += 1
    return checks


def main() -> None:
    rng = Random(202612221213)
    checks = check_two_lists(rng) + check_constant() + check_mixed_nonnull_null(rng)
    print(f"PASS {checks} checks")


if __name__ == "__main__":
    main()
