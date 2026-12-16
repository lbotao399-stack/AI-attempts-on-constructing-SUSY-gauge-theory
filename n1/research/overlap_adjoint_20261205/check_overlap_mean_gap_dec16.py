#!/usr/bin/env python3
"""Exact/numerical checks for overlap_mean_gap_dec16.md."""

from fractions import Fraction
import cmath
import itertools
import math
import random


def free_squared_singular_value(momentum):
    w = sum(1.0 - math.cos(p) for p in momentum) - 1.0
    sine_square = sum(math.sin(p) ** 2 for p in momentum)
    radius = math.sqrt(w * w + sine_square)
    return (1.0 + w / radius) / 2.0


def check_free_spectrum():
    for size in (4, 6, 8, 10, 12):
        spatial = [2.0 * math.pi * k / size for k in range(size)]
        thermal = [2.0 * math.pi * (k + 0.5) / size for k in range(size)]
        least = 1.0
        for p0 in thermal:
            for p1, p2, p3 in itertools.product(spatial, repeat=3):
                least = min(
                    least,
                    free_squared_singular_value((p0, p1, p2, p3)),
                )
        target = math.sin(math.pi / (2.0 * size)) ** 2
        assert abs(least - target) < 5.0e-13


def check_free_gap_constant():
    for exponent in range(1, 12):
        block = 3**exponent
        size = 32 * block
        alpha = Fraction(2, block - 1)
        lower = (1 + alpha) / (1 + alpha * size)
        assert lower >= Fraction(1, 97)
    assert Fraction(1, 8 * 194 * 194) == Fraction(1, 301088)


def optimized_bound(mean_gap, variance):
    ratio = (variance / (mean_gap * mean_gap)) ** (1.0 / 3.0)
    return mean_gap * mean_gap * (1.0 - ratio) ** 3


def check_optimization():
    for mean_gap in (0.02, 0.2, 0.7):
        for fraction in (0.001, 0.03, 0.4, 0.9):
            variance = fraction * mean_gap * mean_gap
            exact = optimized_bound(mean_gap, variance)
            grid = max(
                (mean_gap - mean_gap * k / 200000.0) ** 2
                * (1.0 - variance / (mean_gap * k / 200000.0) ** 2)
                for k in range(1, 200000)
                if (mean_gap * k / 200000.0) ** 2 > variance
            )
            assert abs(grid - exact) < 2.0e-9


def check_circle_mixtures():
    # A deterministic top-law mixture with an exact kernel in its support.
    kernel_weights = [0.25, 0.75]
    kernel_values = [0.0j, 1.0 + 0.0j]
    kernel_mean = sum(
        weight * value for weight, value in zip(kernel_weights, kernel_values)
    )
    kernel_variance = sum(
        weight * abs(value - kernel_mean) ** 2
        for weight, value in zip(kernel_weights, kernel_values)
    )
    kernel_ratio = (kernel_variance / abs(kernel_mean) ** 2) ** (1.0 / 3.0)
    kernel_threshold = abs(kernel_mean) * (1.0 - kernel_ratio)
    kernel_probability = sum(
        weight
        for weight, value in zip(kernel_weights, kernel_values)
        if abs(value) >= kernel_threshold
    )
    assert kernel_probability >= 1.0 - kernel_ratio
    assert sum(
        weight * abs(value) ** 2
        for weight, value in zip(kernel_weights, kernel_values)
    ) >= optimized_bound(abs(kernel_mean), kernel_variance)

    generator = random.Random(20261216)
    for _ in range(400):
        count = generator.randrange(2, 10)
        weights = [generator.random() for _ in range(count)]
        total = sum(weights)
        weights = [weight / total for weight in weights]
        values = [
            (1.0 + cmath.exp(1j * generator.uniform(-math.pi, math.pi))) / 2.0
            for _ in range(count)
        ]
        mean = sum(weight * value for weight, value in zip(weights, values))
        variance = sum(
            weight * abs(value - mean) ** 2
            for weight, value in zip(weights, values)
        )
        mean_gap = abs(mean)
        if mean_gap == 0.0 or variance >= mean_gap * mean_gap:
            continue
        ratio = (variance / (mean_gap * mean_gap)) ** (1.0 / 3.0)
        threshold = mean_gap * (1.0 - ratio)
        probability = sum(
            weight for weight, value in zip(weights, values) if abs(value) >= threshold
        )
        second_moment = sum(weight * abs(value) ** 2 for weight, value in zip(weights, values))
        assert probability + 2.0e-14 >= 1.0 - ratio
        assert second_moment + 2.0e-14 >= optimized_bound(mean_gap, variance)


def check_running_coefficients():
    adjoint_casimir = Fraction(2)
    one_loop = Fraction(3) * adjoint_casimir / 8
    two_loop = Fraction(3) * adjoint_casimir * adjoint_casimir / 64
    # The omitted common factors are pi^-2 and pi^-4 respectively.
    assert one_loop == Fraction(3, 4)
    assert two_loop == Fraction(3, 16)
    # (two-loop coefficient)/(one-loop coefficient) carries pi^-2.
    assert two_loop / one_loop == Fraction(1, 4)
    # Multiplication by beta=4/g_0^2 gives the log and log-log coefficients.
    assert 4 * one_loop == 3
    assert 4 * (two_loop / one_loop) == 1


def main():
    check_free_spectrum()
    check_free_gap_constant()
    check_optimization()
    check_circle_mixtures()
    check_running_coefficients()
    print("overlap mean-gap checks: PASS")


if __name__ == "__main__":
    main()
