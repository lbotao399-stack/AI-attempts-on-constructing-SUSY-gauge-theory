#!/usr/bin/env python3
"""Checks for the folded relative-phase mark criterion."""

from __future__ import annotations

import math

import numpy as np


TOL = 3.0e-10


def hs_square(matrix: np.ndarray) -> float:
    return float(np.vdot(matrix, matrix).real)


def phase_unitary(phases: np.ndarray) -> np.ndarray:
    return np.diag(np.exp(1j * phases))


def folded_data(phases: np.ndarray, cutoff: float) -> tuple[float, float, int]:
    defect = float(sum(np.sin(phases / 2.0) ** 2))
    sine_energy = float(sum(np.sin(phases) ** 2))
    marks = int(sum(np.cos(phases) < cutoff))
    return defect, sine_energy, marks


def check_pointwise() -> tuple[int, float, float]:
    rng = np.random.default_rng(635018)
    cases = 0
    largest_identity_residual = 0.0
    largest_marked_slack = 0.0
    for size in (4, 8, 12, 20):
        for repetition in range(300):
            if repetition == 0:
                phases = np.full(size, math.pi)
            else:
                phases = rng.uniform(-math.pi, math.pi, size=size)
            cutoff = float(rng.uniform(-0.8, 0.8))
            unitary = phase_unitary(phases)
            sine = (unitary - np.conjugate(unitary.T)) / (2j)
            defect, sine_energy, marks = folded_data(phases, cutoff)
            character = 0.5 * (
                size - float(np.trace(unitary).real)
            )
            largest_identity_residual = max(
                largest_identity_residual, abs(defect - character)
            )
            assert abs(defect - character) <= TOL
            assert abs(sine_energy - hs_square(sine)) <= TOL
            d_values = np.sin(phases / 2.0) ** 2
            quartic_identity = sine_energy / 4.0 + float(sum(d_values**2))
            assert abs(defect - quartic_identity) <= TOL
            marked_bound = sine_energy / (2.0 * (1.0 + cutoff)) + marks
            assert defect <= marked_bound + TOL
            largest_marked_slack = max(
                largest_marked_slack, marked_bound - defect
            )
            if marks == 0:
                assert defect <= sine_energy / (2.0 * (1.0 + cutoff)) + TOL
            if repetition == 0:
                assert sine_energy <= TOL
                assert marks == size
                assert abs(defect - size) <= TOL
            cases += 1
    return cases, largest_identity_residual, largest_marked_slack


def quartet_phases(angles: np.ndarray) -> np.ndarray:
    phases: list[float] = []
    for angle in angles:
        phases.extend((2.0 * angle, 2.0 * angle, -2.0 * angle, -2.0 * angle))
    return np.array(phases)


def check_ensemble_vacancy() -> tuple[int, float, float]:
    rng = np.random.default_rng(305635)
    cases = 0
    smallest_probability_margin = 1.0
    smallest_vacancy_margin = 1.0
    cutoff = 0.0
    threshold = 2.5
    b = math.sqrt(15.0 / 16.0)
    d_threshold = (b - math.sqrt(threshold) / 2.0) ** 2
    mark_threshold = (0.25 + math.sqrt(threshold) / 2.0) ** 2
    product_factor = d_threshold ** (
        mark_threshold / (1.0 - d_threshold)
    )

    for _ in range(800):
        sample_count = 40
        weights = rng.random(sample_count)
        weights /= sum(weights)
        defects: list[float] = []
        energies: list[float] = []
        marks: list[int] = []
        vacancies: list[float] = []
        for sample in range(sample_count):
            if rng.random() < 0.008:
                angles = rng.uniform(0.8, math.pi / 2.0, size=3)
            else:
                angles = np.abs(rng.normal(scale=0.07, size=3))
            phases = quartet_phases(angles)
            defect, energy, branch_marks = folded_data(phases, cutoff)
            defects.append(defect)
            energies.append(energy)
            marks.append(branch_marks)
            vacancies.append(float(np.prod(np.cos(angles) ** 2)))

        mean_marks = float(np.dot(weights, marks))
        mean_energy = float(np.dot(weights, energies))
        good_probability = float(
            sum(
                weight
                for weight, branch_marks, defect in zip(weights, marks, defects)
                if branch_marks == 0 and defect <= threshold
            )
        )
        probability_lower = max(
            0.0,
            1.0
            - mean_marks
            - mean_energy / (2.0 * (1.0 + cutoff) * threshold),
        )
        assert good_probability + TOL >= probability_lower
        mean_vacancy = float(np.dot(weights, vacancies))
        branch_radius = math.sqrt((1.0 - cutoff) / 2.0)
        branch_d = (math.sqrt(15.0 / 16.0) - branch_radius) ** 2
        branch_only_lower = max(0.0, 1.0 - mean_marks) * branch_d**3
        assert mean_vacancy + TOL >= branch_only_lower
        vacancy_lower = probability_lower * product_factor
        assert mean_vacancy + TOL >= vacancy_lower
        smallest_probability_margin = min(
            smallest_probability_margin,
            good_probability - probability_lower,
        )
        smallest_vacancy_margin = min(
            smallest_vacancy_margin, mean_vacancy - vacancy_lower
        )
        cases += 1
    return cases, smallest_probability_margin, smallest_vacancy_margin


def check_smooth_sine_expansion() -> tuple[int, float]:
    rng = np.random.default_rng(9911)
    cases = 0
    largest_scaled_remainder = 0.0
    for size in (4, 8, 12):
        for _ in range(200):
            generator = rng.normal(size=(size, size))
            generator = 0.5 * (generator + generator.T)
            scale = float(rng.uniform(1.0e-4, 0.05))
            values, vectors = np.linalg.eigh(generator)
            unitary = (vectors * np.exp(1j * scale * values)) @ vectors.T
            sine = (unitary - np.conjugate(unitary.T)) / (2j)
            linear = scale * generator
            remainder = np.linalg.norm(sine - linear, "fro")
            denominator = scale**3 * max(
                1.0, float(np.linalg.norm(generator, "fro") ** 3)
            )
            largest_scaled_remainder = max(
                largest_scaled_remainder, float(remainder / denominator)
            )
            assert remainder <= scale**3 * float(
                np.linalg.norm(generator, "fro") ** 3
            ) / 6.0 + 2.0e-11
            cases += 1
    return cases, largest_scaled_remainder


def main() -> None:
    pointwise_cases, identity_residual, marked_slack = check_pointwise()
    ensemble_cases, probability_margin, vacancy_margin = check_ensemble_vacancy()
    smooth_cases, scaled_remainder = check_smooth_sine_expansion()
    print("PASS folded relative-phase mark criterion")
    print(f"pointwise phase cases={pointwise_cases}")
    print(f"ensemble vacancy cases={ensemble_cases}")
    print(f"smooth sine-expansion cases={smooth_cases}")
    print(f"largest character residual={identity_residual:.12e}")
    print(f"largest marked-bound slack={marked_slack:.12e}")
    print(f"smallest probability margin={probability_margin:.12e}")
    print(f"smallest vacancy margin={vacancy_margin:.12e}")
    print(f"largest scaled sine remainder={scaled_remainder:.12e}")


if __name__ == "__main__":
    main()
