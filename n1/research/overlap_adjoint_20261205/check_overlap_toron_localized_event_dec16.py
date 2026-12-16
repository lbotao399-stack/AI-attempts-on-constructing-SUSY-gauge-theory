#!/usr/bin/env python3
"""Checks for overlap_toron_localized_event_dec16.md."""

import cmath
import math
import random


def safe(theta, threshold):
    charged = abs(math.pi - 2.0 * theta)
    return charged >= threshold


def haar_probability(threshold):
    return 1.0 - (threshold + math.sin(threshold)) / math.pi


def flat_gap(threshold):
    return threshold / (threshold + 96.0 * math.pi)


def check_safe_intervals_and_integral():
    for threshold in (0.1, 0.4, math.pi / 2.0, 2.7):
        pieces = 400000
        step = math.pi / pieces
        total = 0.0
        event = 0.0
        for index in range(pieces):
            theta = (index + 0.5) * step
            weight = math.sin(theta) ** 2
            total += weight
            if safe(theta, threshold):
                event += weight
        assert abs(event / total - haar_probability(threshold)) < 3.0e-6
    assert abs(flat_gap(math.pi / 2.0) - 1.0 / 193.0) < 2.0e-16
    assert 4 * 193 * 193 == 148996


def localized_event_bound(states, reference_safe_probability, gap):
    """States are (weight, safe, actual sigma, flat sigma, squared error)."""
    actual_safe_probability = sum(weight for weight, is_safe, *_ in states if is_safe)
    epsilon = abs(actual_safe_probability - reference_safe_probability)
    delta = sum(
        weight * error for weight, is_safe, _, _, error in states if is_safe
    )
    actual_event = sum(
        weight for weight, _, actual, _, _ in states if actual >= gap / 2.0
    )
    lower = reference_safe_probability - epsilon - 4.0 * delta / (gap * gap)
    return actual_event, lower


def check_localized_transfer():
    # The resonant complement carries arbitrary error and an exact kernel;
    # it is intentionally absent from delta_h.
    states = [
        (0.30, False, 0.0, 0.0, 10.0),
        (0.25, True, 0.018, 0.020, (0.018 - 0.020) ** 2),
        (0.45, True, 0.030, 0.031, (0.030 - 0.031) ** 2),
    ]
    actual, lower = localized_event_bound(states, 0.66, 0.02)
    assert actual >= lower

    generator = random.Random(20261216)
    for _ in range(2000):
        count = generator.randrange(2, 14)
        weights = [generator.random() for _ in range(count)]
        normalization = sum(weights)
        weights = [weight / normalization for weight in weights]
        gap = generator.uniform(0.01, 0.3)
        data = []
        for weight in weights:
            is_safe = generator.random() < 0.65
            flat = generator.uniform(gap, 1.0) if is_safe else generator.uniform(0.0, gap)
            actual = max(0.0, flat + generator.uniform(-0.15, 0.15))
            error = (actual - flat) ** 2
            if not is_safe:
                error += generator.uniform(0.0, 100.0)
            data.append((weight, is_safe, actual, flat, error))
        actual_safe = sum(weight for weight, is_safe, *_ in data if is_safe)
        reference_safe = min(1.0, max(0.0, actual_safe + generator.uniform(-0.2, 0.2)))
        actual, lower = localized_event_bound(data, reference_safe, gap)
        assert actual + 3.0e-14 >= lower


def check_conditional_pythagoras():
    generator = random.Random(305)
    for _ in range(500):
        count = generator.randrange(2, 12)
        weights = [generator.random() for _ in range(count)]
        normalization = sum(weights)
        weights = [weight / normalization for weight in weights]
        # Scalar circle quadratics obey Re A = |A|^2.
        values = [
            (1.0 + cmath.exp(1j * generator.uniform(-math.pi, math.pi))) / 2.0
            for _ in range(count)
        ]
        flat = (
            1.0 + cmath.exp(1j * generator.uniform(-math.pi, math.pi))
        ) / 2.0
        mean = sum(weight * value for weight, value in zip(weights, values))
        direct = sum(
            weight * abs(value - flat) ** 2
            for weight, value in zip(weights, values)
        )
        variance = mean.real - abs(mean) ** 2
        split = abs(mean - flat) ** 2 + variance
        assert abs(direct - split) < 2.0e-14


def main():
    check_safe_intervals_and_integral()
    check_localized_transfer()
    check_conditional_pythagoras()
    print("overlap localized-toron checks: PASS")


if __name__ == "__main__":
    main()
