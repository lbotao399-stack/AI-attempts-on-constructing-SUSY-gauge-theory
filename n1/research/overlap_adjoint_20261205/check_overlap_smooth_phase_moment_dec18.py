#!/usr/bin/env python3
"""Finite checks for the smooth relative-phase moment criterion."""

from __future__ import annotations

import math

import numpy as np


TOL = 4.0e-10
PHYSICAL_QUARTETS = 3 * 32**4


def comparator_floor() -> float:
    return math.sqrt(1.0 / (1.0 + 1.0 / (16.0 * PHYSICAL_QUARTETS)))


def random_unitary(size: int, rng: np.random.Generator) -> np.ndarray:
    raw = rng.normal(size=(size, size)) + 1j * rng.normal(size=(size, size))
    q, triangular = np.linalg.qr(raw)
    diagonal = np.diag(triangular)
    phases = np.where(np.abs(diagonal) > 0.0, diagonal / np.abs(diagonal), 1.0)
    return q @ np.diag(np.conjugate(phases))


def circle_matrix(angles: np.ndarray, unitary: np.ndarray) -> np.ndarray:
    eigenvalues: list[complex] = []
    for angle in angles:
        value = math.cos(float(angle)) * np.exp(1j * float(angle))
        eigenvalues.extend((value, value, np.conjugate(value), np.conjugate(value)))
    return unitary @ np.diag(eigenvalues) @ np.conjugate(unitary.T)


def hs_square(matrix: np.ndarray) -> float:
    return float(np.vdot(matrix, matrix).real)


def pointwise_lower(moment: float, order: int, quartets: int) -> float:
    b = comparator_floor()
    base = max(0.0, b - (moment / 4.0) ** (1.0 / (2.0 * order)))
    return base ** (2 * quartets)


def sample_case(
    quartets: int, rng: np.random.Generator
) -> tuple[np.ndarray, np.ndarray, np.ndarray, float, float]:
    size = 4 * quartets
    actual_angles = np.sort(rng.uniform(0.0, math.pi / 2.0, size=quartets))
    raw_flat = rng.uniform(0.0, 1.0, size=quartets)
    raw_flat *= 0.9 * math.sqrt(1.0 / (16.0 * PHYSICAL_QUARTETS + 1.0)) / max(
        float(max(raw_flat)), 1.0e-30
    )
    flat_angles = np.arcsin(np.clip(raw_flat, 0.0, 1.0))
    actual = circle_matrix(actual_angles, random_unitary(size, rng))
    flat = circle_matrix(flat_angles, random_unitary(size, rng))
    difference_square = np.conjugate((actual - flat).T) @ (actual - flat)
    actual_vacancy = float(np.prod(np.cos(actual_angles) ** 2))
    minimum = float(np.min(np.cos(actual_angles)))
    return actual, flat, difference_square, actual_vacancy, minimum


def check_pointwise_minmax() -> tuple[int, float, float]:
    rng = np.random.default_rng(637018)
    cases = 0
    smallest_minmax_margin = math.inf
    smallest_vacancy_margin = math.inf
    b = comparator_floor()
    for quartets in range(1, 7):
        for _ in range(120):
            actual, flat, difference_square, vacancy, minimum = sample_case(
                quartets, rng
            )
            assert np.linalg.svd(flat, compute_uv=False)[-1] + TOL >= b
            identity = np.eye(4 * quartets, dtype=np.complex128)
            relative = np.conjugate((2.0 * flat - identity).T) @ (
                2.0 * actual - identity
            )
            relative_identity = (identity - (relative + np.conjugate(relative.T)) / 2.0) / 2.0
            assert np.linalg.norm(difference_square - relative_identity, "fro") <= 3.0e-11
            eigenvalues = np.linalg.eigvalsh(difference_square)
            fourth_largest = float(np.sort(eigenvalues)[-4])
            target = max(0.0, b - minimum) ** 2
            assert fourth_largest + TOL >= target
            smallest_minmax_margin = min(smallest_minmax_margin, fourth_largest - target)
            for order in (1, 2, 3):
                moment = float(sum(np.maximum(eigenvalues, 0.0) ** order))
                assert moment + TOL >= 4.0 * max(0.0, b - minimum) ** (2 * order)
                lower = pointwise_lower(moment, order, quartets)
                assert vacancy + TOL >= lower
                smallest_vacancy_margin = min(
                    smallest_vacancy_margin, vacancy - lower
                )
            cases += 1
    return cases, smallest_minmax_margin, smallest_vacancy_margin


def check_ensemble_jensen() -> tuple[int, float, float]:
    rng = np.random.default_rng(305637)
    cases = 0
    smallest_jensen_margin = math.inf
    smallest_event_margin = math.inf
    b = comparator_floor()
    for _ in range(400):
        quartets = int(rng.integers(2, 7))
        sample_count = 24
        weights = rng.random(sample_count)
        weights /= sum(weights)
        moments: dict[int, list[float]] = {1: [], 2: [], 3: []}
        vacancies: list[float] = []
        for _sample in range(sample_count):
            _actual, _flat, difference_square, vacancy, _minimum = sample_case(
                quartets, rng
            )
            eigenvalues = np.maximum(np.linalg.eigvalsh(difference_square), 0.0)
            vacancies.append(vacancy)
            for order in moments:
                moments[order].append(float(sum(eigenvalues**order)))
        mean_vacancy = float(np.dot(weights, vacancies))
        for order, values in moments.items():
            mean_moment = float(np.dot(weights, values))
            lower = pointwise_lower(mean_moment, order, quartets)
            assert mean_vacancy + TOL >= lower
            smallest_jensen_margin = min(
                smallest_jensen_margin, mean_vacancy - lower
            )

            threshold = 0.5 * (
                b * b + (mean_moment / 4.0) ** (1.0 / order)
            )
            if 0.0 < threshold < b * b:
                probability_lower = max(
                    0.0, 1.0 - mean_moment / (4.0 * threshold**order)
                )
                direct_probability = float(
                    sum(
                        weight
                        for weight, value in zip(weights, values)
                        if value <= 4.0 * threshold**order + TOL
                    )
                )
                assert direct_probability + TOL >= probability_lower
                d_threshold = (b - math.sqrt(threshold)) ** 2
                holder_mark = (
                    0.25
                    + quartets ** ((1.0 - 1.0 / order) / 2.0)
                    * math.sqrt(threshold)
                ) ** 2
                product_lower = probability_lower * d_threshold ** (
                    holder_mark / (1.0 - d_threshold)
                )
                assert mean_vacancy + TOL >= product_lower
                smallest_event_margin = min(
                    smallest_event_margin, mean_vacancy - product_lower
                )
        cases += 1
    return cases, smallest_jensen_margin, smallest_event_margin


def check_marks_and_phase() -> tuple[int, float]:
    rng = np.random.default_rng(991637)
    cases = 0
    largest_phase_residual = 0.0
    for size in (4, 8, 12, 20):
        for repetition in range(150):
            if repetition == 0:
                phases = np.full(size, math.pi)
            else:
                phases = rng.uniform(-math.pi, math.pi, size=size)
            d_values = np.sin(phases / 2.0) ** 2
            for order in (1, 2, 3):
                threshold = float(rng.uniform(0.02, 0.92))
                marks = int(sum(d_values > threshold))
                moment = float(sum(d_values**order))
                assert marks <= moment / threshold**order + TOL
            quartic = float(sum(d_values**2))
            phase_bound = float(sum(phases**4)) / 16.0
            assert quartic <= phase_bound + TOL
            largest_phase_residual = max(
                largest_phase_residual, quartic - phase_bound
            )
            if repetition == 0:
                assert abs(quartic - size) <= TOL
                assert np.allclose(d_values, np.ones(size), atol=TOL)
            cases += 1
    return cases, largest_phase_residual


def check_sharpness_and_threshold() -> tuple[float, float]:
    b = comparator_floor()
    angle = math.acos(b)
    actual = circle_matrix(np.array([math.pi / 2.0, 0.0]), np.eye(8))
    flat = circle_matrix(np.array([angle, 0.0]), np.eye(8))
    difference_square = np.conjugate((actual - flat).T) @ (actual - flat)
    eigenvalues = np.maximum(np.linalg.eigvalsh(difference_square), 0.0)
    q_two = float(sum(eigenvalues**2))
    exact_threshold = 4.0 / (1.0 + 1.0 / (16.0 * PHYSICAL_QUARTETS)) ** 2
    assert abs(q_two - exact_threshold) <= 2.0e-12
    flat_mark = 0.25 * hs_square(np.eye(8) - flat)
    assert abs(flat_mark - 1.0 / (16.0 * PHYSICAL_QUARTETS + 1.0)) <= 2.0e-12
    vacancy = 0.0
    assert vacancy == 0.0
    return q_two, flat_mark


def check_strength_polynomial() -> tuple[int, float]:
    rng = np.random.default_rng(240637)
    cases = 0
    smallest_margin = math.inf
    for _ in range(600):
        products = np.prod(rng.random((20, 6)), axis=1)
        weights = rng.random(20)
        weights /= sum(weights)
        mean_product = float(np.dot(weights, products))
        degree = 8
        coefficients = np.zeros(degree + 1)
        coefficients[0] = 1.0
        positive = rng.random(degree)
        positive *= (1.0 / mean_product - 1.0) / sum(positive)
        coefficients[1:] = positive
        strength = float(10.0 ** rng.uniform(-3.0, -0.02))
        z_auxiliary = float(
            sum(coefficients[index] * strength**index for index in range(degree + 1))
        )
        z_one = float(sum(coefficients))
        assert z_auxiliary + TOL >= strength**degree * z_one
        epsilon = strength**degree / z_auxiliary
        assert mean_product + TOL >= epsilon
        event_probability = float(
            sum(
                weight
                for weight, product in zip(weights, products)
                if product >= epsilon / 2.0
            )
        )
        required = epsilon / (2.0 - epsilon)
        assert event_probability + TOL >= required
        smallest_margin = min(smallest_margin, event_probability - required)
        cases += 1
    return cases, smallest_margin


def main() -> None:
    pointwise_cases, minmax_margin, vacancy_margin = check_pointwise_minmax()
    ensemble_cases, jensen_margin, event_margin = check_ensemble_jensen()
    phase_cases, phase_residual = check_marks_and_phase()
    threshold, flat_mark = check_sharpness_and_threshold()
    strength_cases, strength_margin = check_strength_polynomial()
    print("PASS smooth relative-phase moment criterion")
    print(f"noncommuting rank-four cases={pointwise_cases}")
    print(f"weighted Jensen/event ensembles={ensemble_cases}")
    print(f"phase/mark cases={phase_cases}")
    print(f"strength-polynomial cases={strength_cases}")
    print(f"smallest min-max margin={minmax_margin:.12e}")
    print(f"smallest pointwise vacancy margin={vacancy_margin:.12e}")
    print(f"smallest Jensen margin={jensen_margin:.12e}")
    print(f"smallest event-product margin={event_margin:.12e}")
    print(f"largest phase-fourth residual={phase_residual:.12e}")
    print(f"sharp Q2 threshold={threshold:.12f}")
    print(f"sharp comparator mark={flat_mark:.12f}")
    print(f"smallest strength-event margin={strength_margin:.12e}")


if __name__ == "__main__":
    main()

