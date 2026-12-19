#!/usr/bin/env python3
"""Exact and numerical checks for the identity-comparator collision."""

from __future__ import annotations

from fractions import Fraction
import math

import numpy as np


TOL = 3.0e-10


def polynomial_multiply(left: list[Fraction], right: list[Fraction]) -> list[Fraction]:
    product = [Fraction(0) for _ in range(len(left) + len(right) - 1)]
    for left_degree, left_value in enumerate(left):
        for right_degree, right_value in enumerate(right):
            product[left_degree + right_degree] += left_value * right_value
    return product


def polynomial_derivative(values: list[Fraction]) -> list[Fraction]:
    return [degree * values[degree] for degree in range(1, len(values))]


def polynomial_value(values: list[Fraction], strength: Fraction) -> Fraction:
    return sum(value * strength**degree for degree, value in enumerate(values))


def sample_polynomial(values: list[Fraction]) -> list[Fraction]:
    result = [Fraction(1)]
    for value in values:
        result = polynomial_multiply(result, [value, 1 - value])
    return result


def check_exact_strength_slope() -> tuple[int, Fraction]:
    rng = np.random.default_rng(641305)
    cases = 0
    largest_numerator = Fraction(0)
    for _ in range(900):
        sample_count = int(rng.integers(2, 7))
        quartet_count = int(rng.integers(2, 9))
        base_weights = [Fraction(int(rng.integers(1, 10)), 1) for _ in range(sample_count)]
        spectra = [
            [Fraction(int(rng.integers(0, 10)), 10) for _ in range(quartet_count)]
            for _ in range(sample_count)
        ]
        strength = Fraction(int(rng.integers(1, 10)), 10)

        partition = [Fraction(0) for _ in range(quartet_count + 1)]
        for weight, values in zip(base_weights, spectra, strict=True):
            polynomial = sample_polynomial(values)
            for degree, coefficient in enumerate(polynomial):
                partition[degree] += weight * coefficient

        first = polynomial_derivative(partition)
        second = polynomial_derivative(first)
        z_value = polynomial_value(partition, strength)
        first_value = polynomial_value(first, strength)
        second_value = polynomial_value(second, strength)
        mean_count = strength * first_value / z_value
        strength_slope = (
            mean_count
            + strength**2 * second_value / z_value
            - mean_count**2
        )

        endpoint_weights: list[Fraction] = []
        marks: list[Fraction] = []
        collisions: list[Fraction] = []
        for weight, values in zip(base_weights, spectra, strict=True):
            factor = polynomial_value(sample_polynomial(values), strength)
            endpoint_weights.append(weight * factor / z_value)
            defects = [
                strength * (1 - value) / (value + strength * (1 - value))
                for value in values
            ]
            marks.append(sum(defects, Fraction(0)))
            collisions.append(sum((defect**2 for defect in defects), Fraction(0)))

        direct_mean = sum(
            weight * mark for weight, mark in zip(endpoint_weights, marks, strict=True)
        )
        direct_collision = sum(
            weight * collision
            for weight, collision in zip(endpoint_weights, collisions, strict=True)
        )
        mark_variance = sum(
            weight * (mark - direct_mean) ** 2
            for weight, mark in zip(endpoint_weights, marks, strict=True)
        )
        assert sum(endpoint_weights) == 1
        assert direct_mean == mean_count
        assert direct_collision == direct_mean + mark_variance - strength_slope

        split = sample_count // 2
        groups = [list(range(split)), list(range(split, sample_count))]
        within = Fraction(0)
        conditional_means: list[tuple[Fraction, Fraction]] = []
        for group in groups:
            group_weight = sum((endpoint_weights[index] for index in group), Fraction(0))
            group_mean = sum(
                (endpoint_weights[index] * marks[index] for index in group), Fraction(0)
            ) / group_weight
            conditional_means.append((group_weight, group_mean))
            within += sum(
                (
                    endpoint_weights[index]
                    * (marks[index] - group_mean) ** 2
                    for index in group
                ),
                Fraction(0),
            )
        discarded_mean = sum(
            weight * (group_mean - direct_mean) ** 2
            for weight, group_mean in conditional_means
        )
        assert mark_variance == within + discarded_mean
        largest_numerator = max(largest_numerator, direct_collision)
        cases += 1
    return cases, largest_numerator


def circle_block(defect: float) -> np.ndarray:
    radius = math.sqrt(1.0 - defect)
    angle = math.acos(radius)
    value = radius * np.exp(1j * angle)
    return np.diag([value, value, np.conjugate(value), np.conjugate(value)])


def check_circle_and_vacancy() -> tuple[int, float]:
    rng = np.random.default_rng(637641)
    cases = 0
    smallest_margin = math.inf
    for _ in range(700):
        quartet_count = int(rng.integers(2, 10))
        sample_count = int(rng.integers(2, 12))
        weights = rng.random(sample_count)
        weights /= sum(weights)
        collision_mean = 0.0
        vacancy = 0.0
        for sample_index in range(sample_count):
            defects = rng.uniform(0.0, 0.82, size=quartet_count)
            terminal = np.block(
                [
                    [circle_block(float(defects[i])) if i == j else np.zeros((4, 4), dtype=complex)
                     for j in range(quartet_count)]
                    for i in range(quartet_count)
                ]
            )
            identity = np.eye(4 * quartet_count, dtype=complex)
            defect_matrix = identity - np.real(terminal)
            relative = np.conjugate((terminal - identity).T) @ (terminal - identity)
            assert np.linalg.norm(defect_matrix - relative) <= 2.0e-12
            assert abs(float(np.trace(defect_matrix @ defect_matrix).real) - 4.0 * float(sum(defects**2))) <= TOL
            collision_mean += weights[sample_index] * float(sum(defects**2))
            vacancy += weights[sample_index] * float(np.prod(1.0 - defects))
        lower = max(0.0, 1.0 - collision_mean**0.25) ** (2 * quartet_count)
        assert vacancy + TOL >= lower
        smallest_margin = min(smallest_margin, vacancy - lower)
        cases += 1
    return cases, smallest_margin


def check_collision_sampling() -> tuple[int, float]:
    rng = np.random.default_rng(638641)
    cases = 0
    largest_residual = 0.0
    for _ in range(500):
        quartet_count = int(rng.integers(2, 18))
        defects = rng.uniform(0.0, 1.0, size=quartet_count)
        expected = float(sum(defects**2))
        draws = 20000
        left = rng.random((draws, quartet_count)) < defects
        right = rng.random((draws, quartet_count)) < defects
        empirical = float(np.mean(np.sum(left & right, axis=1)))
        residual = abs(empirical - expected)
        standard = math.sqrt(max(expected, 1.0) / draws)
        assert residual <= 6.0 * standard + 1.0e-3
        largest_residual = max(largest_residual, residual)
        cases += 1
    return cases, largest_residual


def check_strict_improvement_and_sharpness() -> int:
    quartet_count = 8
    defects = np.full(quartet_count, 2.0 / quartet_count)
    assert abs(float(sum(defects)) - 2.0) <= TOL
    assert float(sum(defects**2)) < 1.0
    terminal = np.block(
        [
            [circle_block(float(defects[i])) if i == j else np.zeros((4, 4), dtype=complex)
             for j in range(quartet_count)]
            for i in range(quartet_count)
        ]
    )
    assert min(np.linalg.svd(terminal, compute_uv=False)) > 0.0

    sharp_defects = np.zeros(quartet_count)
    sharp_defects[0] = 1.0
    assert abs(float(sum(sharp_defects**2)) - 1.0) <= TOL
    assert abs(float(np.prod(1.0 - sharp_defects))) <= TOL
    return 2


def main() -> None:
    exact_cases, largest_collision = check_exact_strength_slope()
    circle_cases, vacancy_margin = check_circle_and_vacancy()
    sampling_cases, sampling_residual = check_collision_sampling()
    fixture_cases = check_strict_improvement_and_sharpness()
    total = exact_cases + circle_cases + sampling_cases + fixture_cases
    print("PASS identity-comparator collision and strength-slope budget")
    print(f"exact rational strength ensembles={exact_cases}")
    print(f"circle/vacancy ensembles={circle_cases}")
    print(f"two-list sampling ensembles={sampling_cases}")
    print(f"improvement/sharpness fixtures={fixture_cases}")
    print(f"total checks={total}")
    print(f"largest exact rational collision={largest_collision}")
    print(f"smallest vacancy margin={vacancy_margin:.12e}")
    print(f"largest sampling residual={sampling_residual:.12e}")


if __name__ == "__main__":
    main()
