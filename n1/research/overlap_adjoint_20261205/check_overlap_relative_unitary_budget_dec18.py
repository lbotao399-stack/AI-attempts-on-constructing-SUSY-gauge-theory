#!/usr/bin/env python3
"""Checks for the relative-unitary perturbative terminal budget."""

from __future__ import annotations

import math

import numpy as np


TOL = 3.0e-10


def random_unitary(size: int, rng: np.random.Generator) -> np.ndarray:
    raw = rng.normal(size=(size, size)) + 1j * rng.normal(size=(size, size))
    q, r = np.linalg.qr(raw)
    diagonal = np.diag(r)
    phase = np.where(np.abs(diagonal) > 0.0, diagonal / np.abs(diagonal), 1.0)
    return q @ np.diag(np.conjugate(phase))


def hs_square(matrix: np.ndarray) -> float:
    return float(np.vdot(matrix, matrix).real)


def terminal_from_unitary(unitary: np.ndarray) -> np.ndarray:
    return 0.5 * (np.eye(unitary.shape[0], dtype=np.complex128) + unitary)


def principal_generator(unitary: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    values, vectors = np.linalg.eig(unitary)
    angles = np.angle(values)
    generator = vectors @ np.diag(angles) @ np.linalg.inv(vectors)
    generator = 0.5 * (generator + np.conjugate(generator.T))
    return generator, angles


def check_character_and_log() -> tuple[int, float, float]:
    rng = np.random.default_rng(634018)
    cases = 0
    largest_identity_residual = 0.0
    largest_upper_ratio = 0.0
    for size in (4, 8, 12, 16, 20):
        identity = np.eye(size, dtype=np.complex128)
        for repetition in range(160):
            if repetition == 0:
                left_unitary = identity
                right_unitary = -identity
            else:
                left_unitary = random_unitary(size, rng)
                right_unitary = random_unitary(size, rng)
            actual = terminal_from_unitary(left_unitary)
            flat = terminal_from_unitary(right_unitary)
            for matrix in (actual, flat):
                circle_residual = np.linalg.norm(
                    (matrix + np.conjugate(matrix.T)) / 2.0
                    - np.conjugate(matrix.T) @ matrix,
                    "fro",
                )
                largest_identity_residual = max(
                    largest_identity_residual, float(circle_residual)
                )
                assert circle_residual <= 2.0e-12

            relative = np.conjugate(right_unitary.T) @ left_unitary
            matrix_cost = hs_square(actual - flat)
            character = 0.5 * (
                size - float(np.trace(relative).real)
            )
            assert abs(matrix_cost - character) <= TOL
            generator, angles = principal_generator(relative)
            sine_cost = float(sum(math.sin(float(x) / 2.0) ** 2 for x in angles))
            assert abs(matrix_cost - sine_cost) <= 2.0e-9
            generator_cost = hs_square(generator)
            assert generator_cost / math.pi**2 <= matrix_cost + TOL
            assert matrix_cost <= generator_cost / 4.0 + TOL
            if generator_cost > 0.0:
                largest_upper_ratio = max(
                    largest_upper_ratio, 4.0 * matrix_cost / generator_cost
                )
            cases += 1
    return cases, largest_identity_residual, largest_upper_ratio


def hermitian_exponential(generator: np.ndarray, scale: float) -> np.ndarray:
    values, vectors = np.linalg.eigh(generator)
    return (vectors * np.exp(1j * scale * values)) @ np.conjugate(vectors.T)


def check_variations() -> tuple[int, float, float]:
    rng = np.random.default_rng(7718)
    cases = 0
    largest_first = 0.0
    largest_second_error = 0.0
    step = 2.0e-5
    for size in (4, 8, 12):
        for _ in range(100):
            tangent = rng.normal(size=(size, size)) + 1j * rng.normal(
                size=(size, size)
            )
            tangent = 0.5 * (tangent + np.conjugate(tangent.T))

            def energy(scale: float) -> float:
                path = hermitian_exponential(tangent, scale)
                return 0.5 * (size - float(np.trace(path).real))

            first = (energy(step) - energy(-step)) / (2.0 * step)
            second = (energy(step) - 2.0 * energy(0.0) + energy(-step)) / (
                step**2
            )
            expected_second = 0.5 * hs_square(1j * tangent)
            largest_first = max(largest_first, abs(first))
            largest_second_error = max(
                largest_second_error, abs(second - expected_second)
            )
            assert abs(first) <= 2.0e-9
            assert abs(second - expected_second) <= 1.0e-4
            cases += 1
    return cases, largest_first, largest_second_error


def check_safe_tail_supplier() -> tuple[int, float]:
    rng = np.random.default_rng(99018)
    cases = 0
    smallest_margin = 1.0
    for _ in range(500):
        size = 12
        sample_count = 20
        weights = rng.random(sample_count)
        weights /= sum(weights)
        safe = rng.random(sample_count) > 0.12
        left: list[np.ndarray] = []
        right: list[np.ndarray] = []
        first: list[np.ndarray] = []
        remainder: list[np.ndarray] = []
        for index in range(sample_count):
            right_unitary = random_unitary(size, rng)
            if safe[index]:
                first_generator = rng.normal(scale=0.025, size=(size, size))
                first_generator = 0.5 * (
                    first_generator + first_generator.T
                ).astype(np.complex128)
                remainder_generator = rng.normal(scale=0.008, size=(size, size))
                remainder_generator = 0.5 * (
                    remainder_generator + remainder_generator.T
                ).astype(np.complex128)
                relative = hermitian_exponential(
                    first_generator + remainder_generator, 1.0
                )
                left_unitary = right_unitary @ relative
                first.append(first_generator)
                remainder.append(remainder_generator)
            else:
                left_unitary = random_unitary(size, rng)
                first.append(np.zeros((size, size), dtype=np.complex128))
                remainder.append(np.zeros((size, size), dtype=np.complex128))
            left.append(terminal_from_unitary(left_unitary))
            right.append(terminal_from_unitary(right_unitary))

        actual = sum(
            weights[index] * hs_square(left[index] - right[index])
            for index in range(sample_count)
        )
        supplier = 0.5 * sum(
            weights[index] * hs_square(first[index])
            for index in range(sample_count)
            if safe[index]
        ) + 0.5 * sum(
            weights[index] * hs_square(remainder[index])
            for index in range(sample_count)
            if safe[index]
        ) + size * float(sum(weights[index] for index in range(sample_count) if not safe[index]))
        assert actual <= supplier + TOL
        smallest_margin = min(smallest_margin, supplier - actual)
        cases += 1
    return cases, smallest_margin


def quartet_phase_diagonal(angles: np.ndarray) -> np.ndarray:
    phases: list[complex] = []
    for angle in angles:
        phases.extend(
            (
                np.exp(2j * angle),
                np.exp(2j * angle),
                np.exp(-2j * angle),
                np.exp(-2j * angle),
            )
        )
    return np.diag(np.array(phases, dtype=np.complex128))


def quartet_generator(angles: np.ndarray) -> np.ndarray:
    values: list[float] = []
    for angle in angles:
        values.extend((2.0 * angle, 2.0 * angle, -2.0 * angle, -2.0 * angle))
    return np.diag(np.array(values, dtype=np.complex128))


def check_positive_safe_vacancy() -> tuple[int, float]:
    rng = np.random.default_rng(305634)
    cases = 0
    smallest_margin = 1.0
    threshold = 2.5
    b = math.sqrt(15.0 / 16.0)
    d_threshold = (b - math.sqrt(threshold) / 2.0) ** 2
    mark_threshold = (0.25 + math.sqrt(threshold) / 2.0) ** 2
    factor = d_threshold ** (mark_threshold / (1.0 - d_threshold))
    for _ in range(400):
        sample_count = 30
        weights = rng.random(sample_count)
        weights /= sum(weights)
        safe = rng.random(sample_count) > 0.25
        first_cost = 0.0
        remainder_cost = 0.0
        vacancy = 0.0
        for index in range(sample_count):
            if safe[index]:
                first_angles = rng.normal(scale=0.035, size=3)
                remainder_angles = rng.normal(scale=0.01, size=3)
                total_angles = np.clip(
                    np.abs(first_angles + remainder_angles), 0.0, math.pi / 2.0
                )
                first_cost += weights[index] * hs_square(
                    quartet_generator(first_angles)
                )
                remainder_cost += weights[index] * hs_square(
                    quartet_generator(remainder_angles)
                )
            else:
                total_angles = rng.random(3) * math.pi / 2.0
            relative = quartet_phase_diagonal(total_angles)
            actual = terminal_from_unitary(relative)
            squared_values = np.cos(total_angles) ** 2
            vacancy += weights[index] * float(np.prod(squared_values))
            if safe[index]:
                exact_cost = hs_square(actual - np.eye(12, dtype=np.complex128))
                phase_cost = hs_square(quartet_generator(total_angles))
                assert exact_cost <= phase_cost / 4.0 + TOL

        safe_probability = float(sum(weights[index] for index in range(sample_count) if safe[index]))
        energy = 0.25 * (math.sqrt(first_cost) + math.sqrt(remainder_cost)) ** 2
        lower = max(0.0, safe_probability - energy / threshold) * factor
        assert vacancy + TOL >= lower
        smallest_margin = min(smallest_margin, vacancy - lower)
        cases += 1
    return cases, smallest_margin


def main() -> None:
    character_cases, circle_residual, upper_ratio = check_character_and_log()
    variation_cases, first_residual, second_error = check_variations()
    supplier_cases, supplier_margin = check_safe_tail_supplier()
    vacancy_cases, vacancy_margin = check_positive_safe_vacancy()
    print("PASS relative-unitary perturbative budget")
    print(f"character and principal-log cases={character_cases}")
    print(f"variation cases={variation_cases}")
    print(f"safe/remainder/tail cases={supplier_cases}")
    print(f"positive-safe-event vacancy cases={vacancy_cases}")
    print(f"largest terminal-circle residual={circle_residual:.12e}")
    print(f"largest four-character/log ratio={upper_ratio:.12f}")
    print(f"largest first-variation residual={first_residual:.12e}")
    print(f"largest second-variation error={second_error:.12e}")
    print(f"smallest safe-tail margin={supplier_margin:.12e}")
    print(f"smallest safe-event vacancy margin={vacancy_margin:.12e}")


if __name__ == "__main__":
    main()
