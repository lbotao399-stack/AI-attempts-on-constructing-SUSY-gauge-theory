#!/usr/bin/env python3
"""Exact checks for pressure non-identifiability of quartet collision."""

from __future__ import annotations

from fractions import Fraction
from itertools import product
import math

import numpy as np


def multiply(left: list[Fraction], right: list[Fraction]) -> list[Fraction]:
    result = [Fraction(0) for _ in range(len(left) + len(right) - 1)]
    for i, left_value in enumerate(left):
        for j, right_value in enumerate(right):
            result[i + j] += left_value * right_value
    return result


def factor(values: tuple[int | Fraction, ...]) -> list[Fraction]:
    result = [Fraction(1)]
    for value in values:
        value = Fraction(value)
        result = multiply(result, [value, 1 - value])
    return result


def evaluate(polynomial: list[Fraction], strength: Fraction) -> Fraction:
    return sum(
        coefficient * strength**degree
        for degree, coefficient in enumerate(polynomial)
    )


def binomial(n: int, k: int) -> int:
    return math.comb(n, k)


def circle_block(defect: Fraction) -> np.ndarray:
    numerical = float(defect)
    radius = math.sqrt(1.0 - numerical)
    angle = math.acos(radius)
    value = radius * np.exp(1j * angle)
    return np.diag([value, value, np.conjugate(value), np.conjugate(value)])


def check_pair(n: int, strength: Fraction) -> int:
    law_a = factor(tuple(Fraction(1, 2) for _ in range(n)))
    law_b = [Fraction(0) for _ in range(n + 1)]
    binary_samples = list(product((0, 1), repeat=n))
    for values in binary_samples:
        sample = factor(values)
        for degree, coefficient in enumerate(sample):
            law_b[degree] += coefficient / 2**n
    assert law_a == law_b

    partition = evaluate(law_a, strength)
    p_value = strength / (1 + strength)
    count_probabilities = [
        Fraction(binomial(n, k)) * p_value**k * (1 - p_value) ** (n - k)
        for k in range(n + 1)
    ]
    assert sum(count_probabilities) == 1
    for degree, probability in enumerate(count_probabilities):
        assert law_a[degree] * strength**degree / partition == probability

    mean_count = sum(
        Fraction(k) * probability for k, probability in enumerate(count_probabilities)
    )
    count_variance = sum(
        (Fraction(k) - mean_count) ** 2 * probability
        for k, probability in enumerate(count_probabilities)
    )
    assert mean_count == n * p_value
    assert count_variance == n * p_value * (1 - p_value)

    mark_a = n * p_value
    mark_variance_a = Fraction(0)
    collision_a = n * p_value**2
    assert collision_a == mean_count + mark_variance_a - count_variance

    endpoint_weights_b: list[Fraction] = []
    marks_b: list[Fraction] = []
    for values in binary_samples:
        sample_weight = evaluate(factor(values), strength) / (2**n * partition)
        endpoint_weights_b.append(sample_weight)
        marks_b.append(Fraction(sum(1 - value for value in values)))
    assert sum(endpoint_weights_b) == 1
    mean_b = sum(
        weight * mark for weight, mark in zip(endpoint_weights_b, marks_b, strict=True)
    )
    variance_b = sum(
        weight * (mark - mean_b) ** 2
        for weight, mark in zip(endpoint_weights_b, marks_b, strict=True)
    )
    collision_b = sum(
        weight * mark for weight, mark in zip(endpoint_weights_b, marks_b, strict=True)
    )
    assert mean_b == mean_count
    assert variance_b == count_variance
    assert collision_b == n * p_value
    assert collision_b == mean_b + variance_b - count_variance

    for defect in (Fraction(0), p_value, Fraction(1)):
        block = circle_block(defect)
        identity = np.eye(4, dtype=complex)
        operator_defect = identity - (block + np.conjugate(block.T)) / 2.0
        relative = np.conjugate((block - identity).T) @ (block - identity)
        assert np.linalg.norm(operator_defect - float(defect) * identity) < 2.0e-12
        assert np.linalg.norm(relative - operator_defect) < 2.0e-12

    if n == 8 and strength == Fraction(1, 3):
        assert p_value == Fraction(1, 4)
        assert mean_count == 2
        assert count_variance == Fraction(3, 2)
        assert collision_a == Fraction(1, 2) < 1
        assert collision_b == 2 > 1
    return len(law_a) + len(count_probabilities) + len(binary_samples) + 7


def main() -> None:
    cases = 0
    strengths = [Fraction(value, 12) for value in range(1, 13)]
    for n in range(2, 9):
        for strength in strengths:
            cases += check_pair(n, strength)
    print("PASS exact pressure obstruction for physical collision")
    print(f"exact rational and circle checks={cases}")
    print("threshold fixture: n=8, u=1/3, collision A=1/2, collision B=2")


if __name__ == "__main__":
    main()
