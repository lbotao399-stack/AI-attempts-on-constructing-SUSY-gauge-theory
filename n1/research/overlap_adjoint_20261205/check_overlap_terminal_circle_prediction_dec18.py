#!/usr/bin/env python3
"""Finite checks for the terminal-circle prediction and vacancy bounds."""

from __future__ import annotations

import math

import numpy as np


TOL = 2.0e-10


def poibin(probabilities: list[float]) -> list[float]:
    law = [1.0]
    for probability in probabilities:
        out = [0.0] * (len(law) + 1)
        for degree, weight in enumerate(law):
            out[degree] += weight * (1.0 - probability)
            out[degree + 1] += weight * probability
        law = out
    return law


def hellinger_square(left: list[float], right: list[float]) -> float:
    return sum((math.sqrt(x) - math.sqrt(y)) ** 2 for x, y in zip(left, right))


def random_unitary(size: int, rng: np.random.Generator) -> np.ndarray:
    raw = rng.normal(size=(size, size)) + 1j * rng.normal(size=(size, size))
    q, r = np.linalg.qr(raw)
    phases = np.diag(r)
    phases = np.where(np.abs(phases) > 0.0, phases / np.abs(phases), 1.0)
    return q @ np.diag(np.conjugate(phases))


def circle_matrix(angles: np.ndarray, unitary: np.ndarray) -> np.ndarray:
    eigenvalues: list[complex] = []
    for theta in angles:
        plus = math.cos(float(theta)) * np.exp(1j * float(theta))
        minus = np.conjugate(plus)
        eigenvalues.extend((plus, plus, minus, minus))
    diagonal = np.diag(np.array(eigenvalues, dtype=np.complex128))
    return unitary @ diagonal @ np.conjugate(unitary.T)


def quartet_squared_singular_values(matrix: np.ndarray) -> np.ndarray:
    squared = np.sort(np.linalg.svd(matrix, compute_uv=False) ** 2)
    return np.array([float(np.mean(squared[4 * j : 4 * j + 4])) for j in range(len(squared) // 4)])


def hs_square(matrix: np.ndarray) -> float:
    return float(np.vdot(matrix, matrix).real)


def check_samplewise() -> tuple[int, float, float]:
    rng = np.random.default_rng(633018)
    cases = 0
    largest_ratio = 0.0
    largest_circle_residual = 0.0
    for quartets in range(1, 8):
        size = 4 * quartets
        for repetition in range(100):
            if repetition == 0:
                actual_angles = np.full(quartets, math.pi / 2.0)
                flat_angles = np.zeros(quartets)
                left_unitary = np.eye(size, dtype=np.complex128)
                right_unitary = np.eye(size, dtype=np.complex128)
            else:
                actual_angles = np.sort(rng.random(quartets) * math.pi / 2.0)
                flat_angles = np.sort(rng.random(quartets) * math.pi / 2.0)
                left_unitary = random_unitary(size, rng)
                right_unitary = random_unitary(size, rng)
            actual = circle_matrix(actual_angles, left_unitary)
            flat = circle_matrix(flat_angles, right_unitary)
            identity = np.eye(size, dtype=np.complex128)
            for matrix in (actual, flat):
                residual = np.linalg.norm(
                    (matrix + np.conjugate(matrix.T)) / 2.0
                    - np.conjugate(matrix.T) @ matrix,
                    "fro",
                )
                largest_circle_residual = max(largest_circle_residual, float(residual))
                assert residual <= 2.0e-12

            v = np.sort(np.cos(actual_angles) ** 2)
            w = np.sort(np.cos(flat_angles) ** 2)
            actual_law = poibin([1.0 - float(x) for x in v])
            flat_law = poibin([1.0 - float(x) for x in w])
            h2 = hellinger_square(actual_law, flat_law)
            matrix_bound = 0.5 * hs_square(actual - flat)
            assert h2 <= matrix_bound + TOL

            first_mirsky = sum((math.sqrt(float(x)) - math.sqrt(float(y))) ** 2 for x, y in zip(v, w))
            second_mirsky = sum(
                (math.sqrt(1.0 - float(x)) - math.sqrt(1.0 - float(y))) ** 2
                for x, y in zip(v, w)
            )
            assert first_mirsky <= 0.25 * hs_square(actual - flat) + TOL
            assert second_mirsky <= 0.25 * hs_square((identity - actual) - (identity - flat)) + TOL
            assert h2 <= first_mirsky + second_mirsky + TOL
            if matrix_bound > 0.0:
                largest_ratio = max(largest_ratio, h2 / matrix_bound)
            cases += 1
    return cases, largest_ratio, largest_circle_residual


def conditional_budget(
    samples: list[np.ndarray],
    weights: np.ndarray,
    groups: list[list[int]],
    comparators: list[np.ndarray],
) -> tuple[float, float, list[np.ndarray]]:
    variance = 0.0
    prediction = 0.0
    means: list[np.ndarray] = []
    for indices, comparator in zip(groups, comparators):
        group_weight = float(sum(weights[index] for index in indices))
        mean = sum(weights[index] * samples[index] for index in indices) / group_weight
        means.append(mean)
        variance += sum(
            weights[index] * hs_square(samples[index] - mean) for index in indices
        )
        prediction += group_weight * hs_square(mean - comparator)
    return variance, prediction, means


def check_regression_and_vacancy() -> tuple[int, float, float]:
    rng = np.random.default_rng(1337)
    identities = 0
    largest_discarded = 0.0
    smallest_margin = 1.0
    for trial in range(120):
        quartets = 3
        size = 4 * quartets
        flat_angles = np.array([0.025, 0.04, 0.055])
        flat = circle_matrix(flat_angles, np.eye(size, dtype=np.complex128))
        assert sum(np.sin(flat_angles) ** 2) <= 1.0 / 16.0

        samples: list[np.ndarray] = []
        products: list[float] = []
        for sample_index in range(8):
            perturbation = rng.normal(scale=0.012, size=quartets)
            angles = np.clip(flat_angles + perturbation, 0.0, math.pi / 2.0)
            rotation = random_unitary(size, rng)
            mixing = 0.002 * (trial % 5)
            if mixing == 0.0:
                unitary = np.eye(size, dtype=np.complex128)
            else:
                unitary = np.linalg.qr(
                    np.eye(size, dtype=np.complex128) + mixing * rotation
                )[0]
            matrix = circle_matrix(angles, unitary)
            samples.append(matrix)
            products.append(float(np.prod(np.cos(angles) ** 2)))

        weights = rng.random(8)
        weights /= sum(weights)
        coarse_groups = [[0, 1, 2, 3], [4, 5, 6, 7]]
        coarse_comparators = [flat, flat]
        fine_groups = [[0, 1], [2, 3], [4, 5], [6, 7]]
        fine_comparators = [flat, flat, flat, flat]

        variance0, prediction0, means0 = conditional_budget(
            samples, weights, coarse_groups, coarse_comparators
        )
        variance1, prediction1, means1 = conditional_budget(
            samples, weights, fine_groups, fine_comparators
        )
        direct = sum(weights[index] * hs_square(samples[index] - flat) for index in range(8))
        assert abs(direct - variance0 - prediction0) <= 3.0e-11
        assert abs(direct - variance1 - prediction1) <= 3.0e-11

        discarded = 0.0
        for fine_index, indices in enumerate(fine_groups):
            coarse_index = 0 if fine_index < 2 else 1
            group_weight = float(sum(weights[index] for index in indices))
            discarded += group_weight * hs_square(means1[fine_index] - means0[coarse_index])
        assert abs(variance0 - variance1 - discarded) <= 3.0e-11
        assert abs(prediction1 - prediction0 - discarded) <= 3.0e-11
        largest_discarded = max(largest_discarded, discarded)

        ell_budget = direct
        if ell_budget < 15.0 / 4.0:
            radius = 0.5 * (ell_budget + 15.0 / 4.0)
            b = math.sqrt(15.0 / 16.0)
            d_radius = (b - math.sqrt(radius) / 2.0) ** 2
            mark_radius = (0.25 + math.sqrt(radius) / 2.0) ** 2
            lower = (1.0 - ell_budget / radius) * d_radius ** (
                mark_radius / (1.0 - d_radius)
            )
            actual_zero_probability = float(sum(weight * product for weight, product in zip(weights, products)))
            assert actual_zero_probability + 2.0e-10 >= lower
            smallest_margin = min(smallest_margin, actual_zero_probability - lower)
        identities += 1
    return identities, largest_discarded, smallest_margin


def check_strength_polynomial_and_event() -> tuple[int, float]:
    rng = np.random.default_rng(2401)
    cases = 0
    smallest_event_margin = 1.0
    for _ in range(1000):
        terminal_products = np.prod(rng.random((24, 5)), axis=1)
        weights = rng.random(24)
        weights /= sum(weights)
        mean_product = float(np.dot(weights, terminal_products))

        degree = 7
        coefficients = np.zeros(degree + 1)
        coefficients[0] = 1.0
        positive = rng.random(degree)
        positive *= (1.0 / mean_product - 1.0) / sum(positive)
        coefficients[1:] = positive
        strength = float(10.0 ** rng.uniform(-3.0, -0.01))
        z_zero = coefficients[0]
        z_auxiliary = float(
            sum(coefficients[j] * strength**j for j in range(degree + 1))
        )
        z_one = float(sum(coefficients))
        assert z_auxiliary + TOL >= strength**degree * z_one
        assert abs(z_zero / z_one - mean_product) <= TOL

        epsilon = strength**degree * z_zero / z_auxiliary
        assert mean_product + TOL >= epsilon
        event_probability = float(
            sum(
                weight
                for weight, product in zip(weights, terminal_products)
                if product >= epsilon / 2.0
            )
        )
        required = epsilon / (2.0 - epsilon)
        assert event_probability + TOL >= required
        smallest_event_margin = min(
            smallest_event_margin, event_probability - required
        )
        cases += 1
    return cases, smallest_event_margin


def main() -> None:
    cases, largest_ratio, circle_residual = check_samplewise()
    identities, discarded, margin = check_regression_and_vacancy()
    endpoint_cases, event_margin = check_strength_polynomial_and_event()
    print("PASS terminal-circle prediction and vacancy bounds")
    print(f"samplewise complete-matrix cases={cases}")
    print(f"conditional and vacancy ensembles={identities}")
    print(f"strength-polynomial and terminal-event cases={endpoint_cases}")
    print(f"largest Hellinger/matrix-bound ratio={largest_ratio:.12f}")
    print(f"largest terminal-circle residual={circle_residual:.12e}")
    print(f"largest discarded-mean square={discarded:.12e}")
    print(f"smallest direct-vacancy margin={margin:.12e}")
    print(f"smallest terminal-event margin={event_margin:.12e}")


if __name__ == "__main__":
    main()
