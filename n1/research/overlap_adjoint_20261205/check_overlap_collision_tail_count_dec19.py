#!/usr/bin/env python3
"""Exact checks for the one-threshold physical collision supplier."""

from __future__ import annotations

from fractions import Fraction
from itertools import product
import math


def defect(strength: Fraction, pre_value: Fraction) -> Fraction:
    return strength * (1 - pre_value) / (
        strength + (1 - strength) * pre_value
    )


def threshold_pre_value(strength: Fraction, threshold: Fraction) -> Fraction:
    return strength * (1 - threshold) / (
        strength + threshold * (1 - strength)
    )


def mean(values: list[Fraction], weights: list[Fraction]) -> Fraction:
    return sum(weight * value for weight, value in zip(weights, values, strict=True))


def variance(values: list[Fraction], weights: list[Fraction]) -> Fraction:
    average = mean(values, weights)
    return sum(
        weight * (value - average) ** 2
        for weight, value in zip(weights, values, strict=True)
    )


def exact_layer_cake(values: tuple[Fraction, ...]) -> Fraction:
    levels = sorted(set((Fraction(0), Fraction(1), *values)))
    integral = Fraction(0)
    for left, right in zip(levels, levels[1:]):
        count = sum(value > left for value in values)
        integral += (right * right - left * left) * count
    return integral


def check_pointwise() -> int:
    checks = 0
    grid = [Fraction(i, 24) for i in range(25)]
    for value, threshold in product(grid, repeat=2):
        if threshold == 1:
            continue
        indicator = int(value > threshold)
        assert value * value <= threshold * value + (1 - threshold) * indicator
        assert value * (1 - value) >= (1 - threshold) * (value - indicator)
        checks += 2
        if value in (0, threshold, 1):
            assert value * value == threshold * value + (1 - threshold) * indicator
            checks += 1
    return checks


def check_strength_map() -> int:
    checks = 0
    strengths = [Fraction(i, 16) for i in range(1, 17)]
    pre_values = [Fraction(i, 32) for i in range(33)]
    thresholds = [Fraction(i, 20) for i in range(20)]
    for strength, pre_value, threshold in product(
        strengths, pre_values, thresholds
    ):
        value = defect(strength, pre_value)
        outgoing = pre_value / (strength + (1 - strength) * pre_value)
        assert value == 1 - outgoing
        assert (value > threshold) == (
            pre_value < threshold_pre_value(strength, threshold)
        )
        checks += 2
    return checks


def check_arrays() -> int:
    checks = 0
    grid = [Fraction(i, 8) for i in range(9)]
    thresholds = [Fraction(i, 8) for i in range(8)]
    for length in range(1, 6):
        for values in product(grid, repeat=length):
            total = sum(values)
            collision = sum(value * value for value in values)
            assert exact_layer_cake(values) == collision
            checks += 1
            for threshold in thresholds:
                count = sum(value > threshold for value in values)
                bound = threshold * total + (1 - threshold) * count
                assert collision <= bound
                checks += 1
    return checks


def endpoint_weight(
    pre_values: tuple[Fraction, ...], strength: Fraction
) -> Fraction:
    result = Fraction(1)
    for value in pre_values:
        result *= value + strength * (1 - value)
    return result


def check_laws() -> int:
    checks = 0
    base_states = list(product((Fraction(0), Fraction(1, 2), Fraction(1)), repeat=3))
    base_weights = [Fraction(i + 1, sum(range(1, len(base_states) + 1))) for i in range(len(base_states))]
    groups = [sum(int(value == 0) for value in state) for state in base_states]
    for strength in (Fraction(1, 7), Fraction(1, 3), Fraction(2, 3), Fraction(1)):
        raw_weights = [
            weight * endpoint_weight(state, strength)
            for weight, state in zip(base_weights, base_states, strict=True)
        ]
        partition = sum(raw_weights)
        weights = [weight / partition for weight in raw_weights]
        defect_lists = [tuple(defect(strength, value) for value in state) for state in base_states]
        marks = [sum(values) for values in defect_lists]
        collisions = [sum(value * value for value in values) for values in defect_lists]
        conditional_count_variances = [
            sum(value * (1 - value) for value in values) for values in defect_lists
        ]
        mean_mark = mean(marks, weights)
        collision = mean(collisions, weights)
        mark_variance = variance(marks, weights)
        count_variance = mean(conditional_count_variances, weights) + mark_variance
        assert collision == mean_mark + mark_variance - count_variance
        checks += 1

        for threshold in (Fraction(1, 5), Fraction(1, 2), Fraction(4, 5)):
            counts = [sum(value > threshold for value in values) for values in defect_lists]
            mean_count = mean([Fraction(value) for value in counts], weights)
            assert collision <= threshold * mean_mark + (1 - threshold) * mean_count
            assert mark_variance <= count_variance - (1 - threshold) * (
                mean_mark - mean_count
            )
            checks += 2

            conditional_means: dict[int, tuple[Fraction, Fraction]] = {}
            for group in sorted(set(groups)):
                group_weight = sum(
                    weight for weight, label in zip(weights, groups, strict=True)
                    if label == group
                )
                group_mean = sum(
                    weight * mark
                    for weight, mark, label in zip(weights, marks, groups, strict=True)
                    if label == group
                ) / group_weight
                conditional_means[group] = (group_weight, group_mean)
            within = sum(
                weight * (mark - conditional_means[label][1]) ** 2
                for weight, mark, label in zip(weights, marks, groups, strict=True)
            )
            between = sum(
                group_weight * (group_mean - mean_mark) ** 2
                for group_weight, group_mean in conditional_means.values()
            )
            assert mark_variance == within + between
            checks += 1
    return checks


def binomial_probability(n: int, k: int, probability: Fraction) -> Fraction:
    return Fraction(math.comb(n, k)) * probability**k * (1 - probability) ** (n - k)


def check_pressure_obstruction() -> int:
    n = 8
    strength = Fraction(1, 3)
    threshold = Fraction(1, 4)
    probability = strength / (1 + strength)
    assert probability == threshold

    defects_a = tuple(probability for _ in range(n))
    mean_a = sum(defects_a)
    collision_a = sum(value * value for value in defects_a)
    tail_a = sum(value > threshold for value in defects_a)
    assert mean_a == 2
    assert collision_a == Fraction(1, 2)
    assert tail_a == 0
    assert threshold * mean_a + (1 - threshold) * tail_a == collision_a

    probabilities = [binomial_probability(n, k, probability) for k in range(n + 1)]
    mean_b = sum(Fraction(k) * weight for k, weight in enumerate(probabilities))
    collision_b = mean_b
    tail_b = mean_b
    assert mean_b == 2
    assert collision_b == 2
    assert threshold * mean_b + (1 - threshold) * tail_b == collision_b
    return 9


def main() -> None:
    counts = {
        "pointwise": check_pointwise(),
        "strength_map": check_strength_map(),
        "arrays": check_arrays(),
        "laws_and_total_variance": check_laws(),
        "pressure_obstruction": check_pressure_obstruction(),
    }
    total = sum(counts.values())
    print("PASS one-threshold physical collision supplier")
    print(counts)
    print(f"exact rational checks={total}")
    print("sharp fixture: u=1/3, tau=1/4, q_A=1/2, q_B=2")


if __name__ == "__main__":
    main()
