#!/usr/bin/env python3
"""Finite exact/rational checks for overlap_forward_cyclic_marks_dec22.md."""

from fractions import Fraction
from math import log
from random import Random


def check_spectral(rng: Random) -> int:
    checks = 0
    for _ in range(12000):
        x = Fraction(rng.randrange(0, 10_000), rng.randrange(1, 1000))
        r = Fraction(rng.randrange(1001, 10_000), 1000)
        # The two rational inequalities used around the logarithmic integral.
        assert x / (1 + x) <= r * x / (1 + r * x)
        # Midpoint-free lower Riemann bound for a decreasing integrand.
        lower = (r - 1) * x / (1 + r * x)
        actual = log(float((1 + r * x) / (1 + x)))
        assert float(lower) <= actual + 2e-15
        checks += 2
    return checks


def polynomial_value(coefficients: list[int], t: Fraction) -> Fraction:
    return sum(Fraction(value) * t**degree for degree, value in enumerate(coefficients))


def check_polynomials(rng: Random) -> int:
    checks = 0
    for _ in range(12000):
        degree = rng.randrange(2, 14)
        coefficients = [0] * (degree + 1)
        first = rng.randrange(0, degree + 1)
        for index in range(first, degree + 1):
            coefficients[index] = rng.randrange(0, 100)
        if not any(coefficients):
            coefficients[first] = 1
        t = Fraction(rng.randrange(1, 40), rng.randrange(40, 100))
        alpha = Fraction(rng.randrange(101, 500), 100)
        value = polynomial_value(coefficients, t)
        forward = polynomial_value(coefficients, alpha * t)
        derivative = sum(
            Fraction(index * coefficients[index]) * t**index
            for index in range(1, degree + 1)
        )
        mean = derivative / value
        secant = log(float(forward / value)) / log(float(alpha))
        assert float(mean) <= secant + 3e-14

        # Exact likelihood identity on a finite field mixture.
        field_count = rng.randrange(1, 9)
        field_polynomials = []
        for _field in range(field_count):
            local = [rng.randrange(0, 30) for _ in range(degree + 1)]
            if not any(local):
                local[0] = 1
            field_polynomials.append(local)
        z_t = sum(polynomial_value(local, t) for local in field_polynomials)
        z_forward = sum(polynomial_value(local, alpha * t) for local in field_polynomials)
        expected_likelihood = sum(
            polynomial_value(local, t)
            * polynomial_value(local, alpha * t)
            / polynomial_value(local, t)
            for local in field_polynomials
        ) / z_t
        assert expected_likelihood == z_forward / z_t
        checks += 2
    return checks


def check_constants() -> int:
    checks = 0
    for denominator in range(2, 500):
        t = Fraction(1, denominator)
        alpha = Fraction(2)
        rho_ratio_squared = (alpha * (1 + t) / (1 + alpha * t)) ** 2
        coefficient = 2 * rho_ratio_squared / ((1 + t) * (rho_ratio_squared - 1))
        assert coefficient > 0
        assert abs(float(coefficient) - 8 / 3) < 20 / denominator
        checks += 2
    return checks


def main() -> None:
    rng = Random(20261222)
    checks = check_spectral(rng) + check_polynomials(rng) + check_constants()
    print(f"PASS {checks} checks")


if __name__ == "__main__":
    main()
