#!/usr/bin/env python3
"""Checks for overlap_toron_event_dec16.md."""

from fractions import Fraction
import math
import random


def haar_safe_fraction():
    integral_total = math.pi / 2.0
    integral_one_end = math.pi / 8.0 - 0.25
    return 2.0 * integral_one_end / integral_total


def check_haar_fraction():
    exact = 0.5 - 1.0 / math.pi
    assert abs(haar_safe_fraction() - exact) < 2.0e-15
    # Direct midpoint quadrature against normalized SU(2) Haar density.
    pieces = 400000
    step = math.pi / pieces
    total = 0.0
    safe = 0.0
    for index in range(pieces):
        theta = (index + 0.5) * step
        weight = math.sin(theta) ** 2
        total += weight
        if theta <= math.pi / 4.0 or theta >= 3.0 * math.pi / 4.0:
            safe += weight
    assert abs(safe / total - exact) < 2.0e-10


def check_flat_gap():
    for exponent in range(1, 12):
        block = 3**exponent
        size = 32 * block
        alpha = Fraction(2, block - 1)
        lower = (1 + alpha) / (1 + 2 * alpha * size)
        assert lower >= Fraction(1, 193)
    assert 386 * 386 == 148996


def event_transfer(actual, reference, tau):
    """Finite coupling: tuples are (probability, actual sigma, reference sigma)."""
    reference_event = sum(weight for weight, _, ref in actual if ref >= 2.0 * tau)
    delta = sum(weight * (value - ref) ** 2 for weight, value, ref in actual)
    actual_event = sum(weight for weight, value, _ in actual if value >= tau)
    return actual_event, reference_event - delta / (tau * tau)


def check_event_transfer():
    # Includes an atom at the exact resonant kernel.
    samples = [
        (0.20, 0.0, 0.0),
        (0.35, 0.018, 0.020),
        (0.45, 0.030, 0.031),
    ]
    actual_event, lower = event_transfer(samples, samples, 0.01)
    assert actual_event >= lower

    generator = random.Random(20261216)
    for _ in range(1000):
        count = generator.randrange(2, 12)
        weights = [generator.random() for _ in range(count)]
        normalization = sum(weights)
        weights = [weight / normalization for weight in weights]
        tau = generator.uniform(0.02, 0.2)
        triples = []
        for weight in weights:
            reference = generator.uniform(0.0, 1.0)
            actual_value = max(0.0, reference + generator.uniform(-0.1, 0.1))
            triples.append((weight, actual_value, reference))
        actual_event, lower = event_transfer(triples, triples, tau)
        assert actual_event + 2.0e-14 >= lower


def check_oscillation_bound():
    generator = random.Random(305)
    for _ in range(100):
        values = [generator.uniform(-3.0, 3.0) for _ in range(200)]
        weights = [math.exp(-value) for value in values]
        minimum_density = min(weights) / (sum(weights) / len(weights))
        oscillation = max(values) - min(values)
        assert minimum_density + 2.0e-14 >= math.exp(-oscillation)


def main():
    check_haar_fraction()
    check_flat_gap()
    check_event_transfer()
    check_oscillation_bound()
    print("overlap toron-event checks: PASS")


if __name__ == "__main__":
    main()
