#!/usr/bin/env python3
"""Checks for quartic prediction and the two-list collision supplier."""

from __future__ import annotations

import math
from fractions import Fraction

import numpy as np


TOL = 5.0e-10
PHYSICAL_QUARTETS = 3 * 32**4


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


def schatten_four_fourth(matrix: np.ndarray) -> float:
    square = np.conjugate(matrix.T) @ matrix
    return float(np.trace(square @ square).real)


def hs_square(matrix: np.ndarray) -> float:
    return float(np.vdot(matrix, matrix).real)


def weighted_mean(
    matrices: list[np.ndarray], weights: np.ndarray, indices: list[int]
) -> np.ndarray:
    total = float(sum(weights[index] for index in indices))
    return sum(weights[index] * matrices[index] for index in indices) / total


def random_terminal_ensemble(
    rng: np.random.Generator, quartets: int, count: int
) -> tuple[list[np.ndarray], np.ndarray, np.ndarray]:
    size = 4 * quartets
    matrices: list[np.ndarray] = []
    for _ in range(count):
        angles = rng.uniform(0.0, 0.45, size=quartets)
        matrices.append(circle_matrix(angles, random_unitary(size, rng)))
    flat_scale = math.sqrt(1.0 / (16.0 * PHYSICAL_QUARTETS + 1.0))
    flat_angles = rng.uniform(0.0, flat_scale, size=quartets)
    comparator = circle_matrix(flat_angles, random_unitary(size, rng))
    weights = rng.random(count)
    weights /= sum(weights)
    return matrices, comparator, weights


def check_quartic_prediction() -> tuple[int, float, float]:
    rng = np.random.default_rng(638018)
    cases = 0
    smallest_single_margin = math.inf
    smallest_nested_margin = math.inf
    for _ in range(500):
        quartets = int(rng.integers(2, 6))
        matrices, comparator, weights = random_terminal_ensemble(rng, quartets, 12)
        direct = float(
            sum(
                weights[index]
                * schatten_four_fourth(matrices[index] - comparator)
                for index in range(12)
            )
        )

        coarse_groups = [list(range(0, 6)), list(range(6, 12))]
        fine_groups = [list(range(start, start + 3)) for start in (0, 3, 6, 9)]
        coarse_means = [
            weighted_mean(matrices, weights, indices) for indices in coarse_groups
        ]
        fine_means = [
            weighted_mean(matrices, weights, indices) for indices in fine_groups
        ]

        fluctuation_coarse = 0.0
        prediction_coarse = 0.0
        for group_index, indices in enumerate(coarse_groups):
            group_weight = float(sum(weights[index] for index in indices))
            fluctuation_coarse += sum(
                weights[index]
                * schatten_four_fourth(matrices[index] - coarse_means[group_index])
                for index in indices
            )
            prediction_coarse += group_weight * schatten_four_fourth(
                coarse_means[group_index] - comparator
            )
        single_bound = (
            fluctuation_coarse ** 0.25 + prediction_coarse ** 0.25
        ) ** 4
        assert direct <= single_bound + TOL
        smallest_single_margin = min(smallest_single_margin, single_bound - direct)

        fluctuation_fine = 0.0
        discarded = 0.0
        for fine_index, indices in enumerate(fine_groups):
            coarse_index = 0 if fine_index < 2 else 1
            group_weight = float(sum(weights[index] for index in indices))
            fluctuation_fine += sum(
                weights[index]
                * schatten_four_fourth(matrices[index] - fine_means[fine_index])
                for index in indices
            )
            discarded += group_weight * schatten_four_fourth(
                fine_means[fine_index] - coarse_means[coarse_index]
            )
        nested_bound = (
            fluctuation_fine ** 0.25
            + discarded ** 0.25
            + prediction_coarse ** 0.25
        ) ** 4
        assert direct <= nested_bound + TOL
        smallest_nested_margin = min(smallest_nested_margin, nested_bound - direct)
        cases += 1
    return cases, smallest_single_margin, smallest_nested_margin


def elementary_two(values: np.ndarray) -> float:
    return float(
        sum(
            values[left] * values[right]
            for left in range(len(values))
            for right in range(left + 1, len(values))
        )
    )


def check_replica_and_square_free() -> tuple[int, float, float]:
    rng = np.random.default_rng(305638)
    cases = 0
    largest_character_residual = 0.0
    largest_replica_residual = 0.0
    for size in (4, 8, 12, 20):
        for repetition in range(150):
            phases = (
                np.full(size, math.pi)
                if repetition == 0
                else rng.uniform(-math.pi, math.pi, size=size)
            )
            unitary = np.diag(np.exp(1j * phases))
            values = np.sin(phases / 2.0) ** 2
            q_two = float(sum(values**2))
            character = (
                3.0 * size / 8.0
                - 0.5 * float(np.trace(unitary).real)
                + 0.125 * float(np.trace(unitary @ unitary).real)
            )
            largest_character_residual = max(
                largest_character_residual, abs(q_two - character)
            )
            assert abs(q_two - character) <= TOL

            first = float(sum(values))
            second = elementary_two(values)
            assert abs(q_two - (first * first - 2.0 * second)) <= TOL

            sample_count = 10000
            left = rng.random((sample_count, size)) < values
            right = rng.random((sample_count, size)) < values
            empirical = float(np.mean(np.sum(left & right, axis=1)))
            residual = abs(empirical - q_two)
            largest_replica_residual = max(largest_replica_residual, residual)
            standard = math.sqrt(max(q_two, 1.0) / sample_count)
            assert residual <= 6.0 * standard + 2.0e-3

            polynomial = np.poly1d([1.0])
            for value in values:
                polynomial *= np.poly1d([float(value), 1.0])
            coefficients = polynomial.c[::-1]
            assert abs(coefficients[1] - first) <= TOL
            assert abs(coefficients[2] - second) <= 3.0e-9
            logarithmic_second = 2.0 * coefficients[2] - coefficients[1] ** 2
            assert abs(q_two + logarithmic_second) <= 4.0e-9
            if repetition == 0:
                assert abs(q_two - size) <= TOL
            cases += 1
    return cases, largest_character_residual, largest_replica_residual


def multiply_fraction_polynomials(
    left: list[Fraction], right: list[Fraction]
) -> list[Fraction]:
    product = [Fraction(0) for _ in range(len(left) + len(right) - 1)]
    for left_degree, left_value in enumerate(left):
        for right_degree, right_value in enumerate(right):
            product[left_degree + right_degree] += left_value * right_value
    return product


def quartet_factor(label: int) -> list[Fraction]:
    factor = [Fraction(1)]
    linear = [Fraction(1), Fraction(label, 3)]
    for _ in range(4):
        factor = multiply_fraction_polynomials(factor, linear)
    return factor


def check_averaged_one_copy_counterexample() -> tuple[int, Fraction]:
    pairs = [(0, 0), (0, 1), (0, 2), (0, 3), (1, 1),
             (1, 2), (1, 3), (2, 2), (2, 3), (3, 3)]
    signed_weights = [5, -87, -282, -1, 405, -81, -282, 405, -87, 5]
    positive_total = sum(weight for weight in signed_weights if weight > 0)
    negative_total = -sum(weight for weight in signed_weights if weight < 0)
    assert positive_total == negative_total == 820

    signed_polynomial = [Fraction(0) for _ in range(9)]
    signed_q_two = Fraction(0)
    identity = np.eye(4)
    skew = np.block([[np.zeros((2, 2)), identity[:2, :2]],
                     [-identity[:2, :2], np.zeros((2, 2))]])
    assert np.allclose(skew.T, -skew)
    assert np.allclose(skew.T @ skew, identity)

    for (left, right), weight in zip(pairs, signed_weights, strict=True):
        polynomial = multiply_fraction_polynomials(
            quartet_factor(left), quartet_factor(right)
        )
        for degree, coefficient in enumerate(polynomial):
            signed_polynomial[degree] += weight * coefficient
        signed_q_two += weight * 4 * (Fraction(left, 3) ** 2 + Fraction(right, 3) ** 2)

        for label in (left, right):
            d_value = label / 3.0
            terminal = (1.0 - d_value) * identity + math.sqrt(
                d_value * (1.0 - d_value)
            ) * skew
            d_matrix = (terminal - identity).T @ (terminal - identity)
            assert np.allclose(terminal.T @ terminal, (1.0 - d_value) * identity)
            assert np.allclose(d_matrix, d_value * identity)

    assert all(coefficient == 0 for coefficient in signed_polynomial)
    normalized_difference = signed_q_two / positive_total
    assert normalized_difference == Fraction(-32, 41)
    return len(pairs), normalized_difference


def check_two_copy_derivative() -> tuple[int, float]:
    rng = np.random.default_rng(260638)
    cases = 0
    largest_residual = 0.0
    for _ in range(600):
        samples = rng.uniform(0.0, 1.0, size=(16, 7))
        weights = rng.random(16)
        weights /= sum(weights)
        trace_values = np.sum(samples, axis=1)
        e_two_values = np.array([elementary_two(row) for row in samples])
        mixed = float(np.dot(weights, trace_values**2))
        one_copy_second = 2.0 * float(np.dot(weights, e_two_values))
        q_two = float(np.dot(weights, np.sum(samples**2, axis=1)))
        residual = abs(q_two - (mixed - one_copy_second))
        assert residual <= TOL
        largest_residual = max(largest_residual, residual)
        cases += 1
    return cases, largest_residual


def check_stronger_square_threshold() -> tuple[int, float]:
    rng = np.random.default_rng(634638)
    b = math.sqrt(1.0 / (1.0 + 1.0 / (16.0 * PHYSICAL_QUARTETS)))
    threshold = 4.0 * b * b
    cases = 0
    smallest_margin = math.inf
    for _ in range(400):
        quartets = 3
        matrices, comparator, weights = random_terminal_ensemble(rng, quartets, 20)
        losses = np.array([hs_square(matrix - comparator) for matrix in matrices])
        budget = float(np.dot(weights, losses))
        radius = 0.5 * (budget + threshold)
        if budget >= radius:
            continue
        d_radius = (b - math.sqrt(radius) / 2.0) ** 2
        mark_radius = (0.25 + math.sqrt(radius) / 2.0) ** 2
        lower = (1.0 - budget / radius) * d_radius ** (
            mark_radius / (1.0 - d_radius)
        )
        actual_products = []
        for matrix in matrices:
            singular = np.sort(np.linalg.svd(matrix, compute_uv=False) ** 2)
            actual_products.append(
                float(np.prod([np.mean(singular[4*j:4*j+4]) for j in range(quartets)]))
            )
        actual = float(np.dot(weights, actual_products))
        assert actual + TOL >= lower
        smallest_margin = min(smallest_margin, actual - lower)
        cases += 1
    return cases, smallest_margin


def check_perturbative_onset() -> tuple[int, float]:
    rng = np.random.default_rng(991638)
    cases = 0
    largest_scaled_error = 0.0
    for size in (4, 8, 12):
        for _ in range(120):
            raw = rng.normal(size=(size, size)) + 1j * rng.normal(size=(size, size))
            generator = 0.5 * (raw + np.conjugate(raw.T))
            eigenvalues, vectors = np.linalg.eigh(generator)
            scale = float(rng.uniform(1.0e-4, 0.03))
            relative = (vectors * np.exp(1j * scale * eigenvalues)) @ np.conjugate(
                vectors.T
            )
            identity = np.eye(size, dtype=np.complex128)
            d_matrix = (identity - (relative + np.conjugate(relative.T)) / 2.0) / 2.0
            exact = float(np.trace(d_matrix @ d_matrix).real)
            leading = scale**4 * float(np.trace(np.linalg.matrix_power(generator, 4)).real) / 16.0
            denominator = max(scale**6 * float(sum(np.abs(eigenvalues) ** 6)), 1.0e-30)
            scaled_error = abs(exact - leading) / denominator
            assert scaled_error <= 0.04
            largest_scaled_error = max(largest_scaled_error, scaled_error)
            cases += 1
    return cases, largest_scaled_error


def main() -> None:
    prediction_cases, single_margin, nested_margin = check_quartic_prediction()
    replica_cases, character_residual, replica_residual = check_replica_and_square_free()
    derivative_cases, derivative_residual = check_two_copy_derivative()
    counterexample_cases, counterexample_gap = check_averaged_one_copy_counterexample()
    square_cases, square_margin = check_stronger_square_threshold()
    onset_cases, onset_error = check_perturbative_onset()
    print("PASS quartic prediction and same-label replica supplier")
    print(f"quartic prediction ensembles={prediction_cases}")
    print(f"replica/square-free cases={replica_cases}")
    print(f"two-copy derivative ensembles={derivative_cases}")
    print(f"exact averaged one-copy counterexample support={counterexample_cases}")
    print(f"strengthened square-threshold ensembles={square_cases}")
    print(f"perturbative onset cases={onset_cases}")
    print(f"smallest single-conditioning margin={single_margin:.12e}")
    print(f"smallest nested-conditioning margin={nested_margin:.12e}")
    print(f"largest character residual={character_residual:.12e}")
    print(f"largest replica sampling residual={replica_residual:.12e}")
    print(f"largest two-copy derivative residual={derivative_residual:.12e}")
    print(f"exact one-copy-indistinguishable Q2 gap={counterexample_gap}")
    print(f"smallest strengthened-square margin={square_margin:.12e}")
    print(f"largest scaled perturbative error={onset_error:.12e}")


if __name__ == "__main__":
    main()

