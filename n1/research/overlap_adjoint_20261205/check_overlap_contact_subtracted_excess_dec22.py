#!/usr/bin/env python3
"""Finite checks for overlap_contact_subtracted_excess_dec22.md."""

from fractions import Fraction
from math import log
from random import Random


def multiply(left: list[Fraction], right: list[Fraction]) -> list[Fraction]:
    result = [Fraction(0)] * (len(left) + len(right) - 1)
    for i, first in enumerate(left):
        for j, second in enumerate(right):
            result[i + j] += first * second
    return result


def evaluate(coefficients: list[Fraction], t: Fraction) -> Fraction:
    return sum(coefficient * t**degree for degree, coefficient in enumerate(coefficients))


def nonnull_polynomial(n: int, singular_squares: list[Fraction]) -> list[Fraction]:
    # (1+t)^(n-2m) product_j ((1+t)^2+s_j^2 t^2)
    polynomial = [Fraction(1)]
    for _ in range(n - 2 * len(singular_squares)):
        polynomial = multiply(polynomial, [Fraction(1), Fraction(1)])
    for singular_square in singular_squares:
        polynomial = multiply(
            polynomial,
            [Fraction(1), Fraction(2), Fraction(1) + singular_square],
        )
    return polynomial


def contact_polynomial(n: int) -> list[Fraction]:
    polynomial = [Fraction(1)]
    for _ in range(n):
        polynomial = multiply(polynomial, [Fraction(1), Fraction(1)])
    return polynomial


def check_fieldwise(rng: Random) -> int:
    checks = 0
    for _ in range(14000):
        n = rng.randrange(2, 14)
        pair_count = rng.randrange(0, n // 2 + 1)
        singular_squares = [
            Fraction(rng.randrange(0, 200), rng.randrange(1, 50))
            for _ in range(pair_count)
        ]
        source = nonnull_polynomial(n, singular_squares)
        contact = contact_polynomial(n)
        t = Fraction(rng.randrange(1, 30), rng.randrange(40, 150))
        forward = Fraction(rng.randrange(101, 400), 100)
        excess_t = evaluate(source, t) - evaluate(contact, t)
        excess_forward = evaluate(source, forward * t) - evaluate(contact, forward * t)
        assert excess_t >= 0
        assert excess_forward >= excess_t
        checks += 2
    return checks


def check_integrated_bound(rng: Random) -> int:
    checks = 0
    for _ in range(12000):
        n = rng.randrange(2, 12)
        fields: list[tuple[Fraction, list[Fraction]]] = []
        for _field in range(rng.randrange(1, 6)):
            pair_count = rng.randrange(0, n // 2 + 1)
            singular_squares = [
                Fraction(rng.randrange(0, 100), rng.randrange(1, 30))
                for _ in range(pair_count)
            ]
            p0 = Fraction(rng.randrange(1, 20))
            fields.append(
                (
                    p0,
                    [p0 * coefficient for coefficient in nonnull_polynomial(n, singular_squares)],
                )
            )
        for _field in range(rng.randrange(1, 5)):
            null_polynomial = [Fraction(0), Fraction(0)] + [
                Fraction(rng.randrange(0, 30)) for _ in range(n - 1)
            ]
            if not any(null_polynomial):
                null_polynomial[2] = 1
            fields.append((Fraction(0), null_polynomial))

        t = Fraction(rng.randrange(1, 10), rng.randrange(100, 300))
        contact = contact_polynomial(n)
        z0 = sum(p0 for p0, _source in fields)

        def z(at: Fraction) -> Fraction:
            return sum(evaluate(source, at) for _p0, source in fields)

        def x(at: Fraction) -> Fraction:
            excess = sum(
                evaluate(source, at) - p0 * evaluate(contact, at)
                for p0, source in fields
            )
            return excess / (z0 * evaluate(contact, at))

        z_t = z(t)
        mean = sum(
            sum(Fraction(degree) * coefficient * t**degree for degree, coefficient in enumerate(source))
            for _p0, source in fields
        ) / z_t
        q = (Fraction(1) + 2 * t) ** n / (Fraction(1) + t) ** n
        coefficient = Fraction(8, 3)
        bound = Fraction(n) * t / (1 + t) + coefficient * (
            log(float((1 + x(2 * t)) / (1 + x(t))))
            + log(float(q)) * float(x(t) / (1 + x(t)))
        )
        assert float(mean) <= float(bound) + 2e-12
        checks += 1
    return checks


def check_threshold() -> int:
    checks = 0
    for denominator in range(100, 20000):
        n = 12
        t = Fraction(1, denominator * n)
        contact = Fraction(n) * t / (1 + t)
        q = ((1 + 2 * t) / (1 + t)) ** n
        if contact <= Fraction(1, 8) and q <= 2:
            x_forward = Fraction(1, 16)
            x_base = q * x_forward
            exact_bound = float(contact) + Fraction(8, 3) * (
                log(float(1 + x_forward))
                + log(float(q)) * float(x_base / (1 + x_base))
            )
            assert exact_bound <= Fraction(5, 8)
            checks += 1
    assert checks > 1000
    return checks


def main() -> None:
    rng = Random(202612221417)
    checks = check_fieldwise(rng) + check_integrated_bound(rng) + check_threshold()
    print(f"PASS {checks} checks")


if __name__ == "__main__":
    main()
