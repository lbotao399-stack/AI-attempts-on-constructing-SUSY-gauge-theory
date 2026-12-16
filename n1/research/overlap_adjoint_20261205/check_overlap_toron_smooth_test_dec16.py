#!/usr/bin/env python3
"""Checks for overlap_toron_smooth_test_dec16.md."""

import cmath
import math
import random


def cutoff(phi, lower, upper):
    value = abs(phi)
    if value <= lower:
        return 0.0
    if value >= upper:
        return 1.0
    return (value - lower) / (upper - lower)


def coefficient(index, lower, upper):
    if index == 0:
        return 2.0 - (upper + lower) / math.pi
    return (
        2.0
        * (math.cos(index * upper) - math.cos(index * lower))
        / (math.pi * (upper - lower) * index * index)
    )


def partial_sum(phi, lower, upper, order):
    value = coefficient(0, lower, upper) / 2.0
    for index in range(1, order + 1):
        value += coefficient(index, lower, upper) * math.cos(index * phi)
    return value


def check_fourier_series():
    for lower, upper in ((0.2, 0.8), (math.pi / 3.0, math.pi / 2.0)):
        for order in (10, 40, 160):
            error = 0.0
            for point in range(20001):
                phi = -math.pi + 2.0 * math.pi * point / 20000.0
                error = max(
                    error,
                    abs(cutoff(phi, lower, upper) - partial_sum(phi, lower, upper, order)),
                )
            bound = 4.0 / (math.pi * (upper - lower) * order)
            assert error <= bound + 2.0e-12


def check_character_identity():
    generator = random.Random(20261216)
    for _ in range(10000):
        theta = generator.uniform(0.0, math.pi)
        for index in range(1, 12):
            left = math.cos(index * (math.pi - 2.0 * theta))
            adjoint_trace = 1.0 + 2.0 * math.cos(2.0 * index * theta)
            right = ((-1) ** index) * (adjoint_trace - 1.0) / 2.0
            assert abs(left - right) < 4.0e-14


def smooth_event_bound(states, reference_mean, gap):
    """States: (weight, cutoff, actual sigma, flat sigma, squared error)."""
    actual_mean = sum(weight * value for weight, value, *_ in states)
    eta = abs(actual_mean - reference_mean)
    delta = sum(weight * value * error for weight, value, _, _, error in states)
    actual_event = sum(
        weight for weight, _, actual, _, _ in states if actual >= gap / 2.0
    )
    lower = reference_mean - eta - 4.0 * delta / (gap * gap)
    return actual_event, lower


def check_smooth_transfer():
    # The resonant state has cutoff zero and may carry arbitrary error.
    fixture = [
        (0.30, 0.0, 0.0, 0.0, 100.0),
        (0.70, 1.0, 0.030, 0.040, 0.0001),
    ]
    actual, lower = smooth_event_bound(fixture, 0.65, 0.04)
    assert actual >= lower

    generator = random.Random(605)
    for _ in range(2000):
        count = generator.randrange(2, 14)
        weights = [generator.random() for _ in range(count)]
        normalization = sum(weights)
        weights = [weight / normalization for weight in weights]
        gap = generator.uniform(0.02, 0.3)
        states = []
        for weight in weights:
            value = generator.random()
            if value > 0.0:
                flat = generator.uniform(gap, 1.0)
            else:
                flat = generator.uniform(0.0, gap)
            actual = max(0.0, flat + generator.uniform(-0.15, 0.15))
            error = (actual - flat) ** 2
            states.append((weight, value, actual, flat, error))
        actual_mean = sum(weight * value for weight, value, *_ in states)
        reference_mean = min(
            1.0, max(0.0, actual_mean + generator.uniform(-0.2, 0.2))
        )
        actual, lower = smooth_event_bound(states, reference_mean, gap)
        assert actual + 4.0e-14 >= lower


def check_weighted_pythagoras():
    generator = random.Random(305)
    for _ in range(300):
        groups = generator.randrange(2, 8)
        direct = 0.0
        split = 0.0
        group_weights = [generator.random() for _ in range(groups)]
        group_normalization = sum(group_weights)
        group_weights = [weight / group_normalization for weight in group_weights]
        for group_weight in group_weights:
            cutoff_weight = generator.random()
            count = generator.randrange(2, 10)
            weights = [generator.random() for _ in range(count)]
            normalization = sum(weights)
            weights = [weight / normalization for weight in weights]
            values = [
                (1.0 + cmath.exp(1j * generator.uniform(-math.pi, math.pi))) / 2.0
                for _ in range(count)
            ]
            flat = (
                1.0 + cmath.exp(1j * generator.uniform(-math.pi, math.pi))
            ) / 2.0
            mean = sum(weight * value for weight, value in zip(weights, values))
            direct += group_weight * cutoff_weight * sum(
                weight * abs(value - flat) ** 2
                for weight, value in zip(weights, values)
            )
            variance = mean.real - abs(mean) ** 2
            split += group_weight * cutoff_weight * (
                abs(mean - flat) ** 2 + variance
            )
        assert abs(direct - split) < 3.0e-14


def check_benchmark():
    lower = math.pi / 3.0
    upper = math.pi / 2.0
    gap = lower / (lower + 96.0 * math.pi)
    assert abs(gap - 1.0 / 289.0) < 2.0e-16
    haar_floor = 0.5 - 1.0 / math.pi
    # Direct Haar quadrature of the smooth cutoff is above the hard-event floor.
    pieces = 400000
    step = math.pi / pieces
    total = 0.0
    weighted = 0.0
    for point in range(pieces):
        theta = (point + 0.5) * step
        weight = math.sin(theta) ** 2
        phi = math.pi - 2.0 * theta
        total += weight
        weighted += weight * cutoff(phi, lower, upper)
    assert weighted / total > haar_floor


def main():
    check_fourier_series()
    check_character_identity()
    check_smooth_transfer()
    check_weighted_pythagoras()
    check_benchmark()
    print("overlap smooth-toron checks: PASS")


if __name__ == "__main__":
    main()
