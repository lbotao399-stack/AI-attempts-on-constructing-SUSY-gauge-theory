#!/usr/bin/env python3
"""Finite checks for the bounded chiral-angle Hellinger comparison."""

from __future__ import annotations

import itertools
import math
import random

import numpy as np


TOL = 3.0e-11


def q_of(v: float, strength: float) -> float:
    return strength * (1.0 - v) / (v + strength * (1.0 - v))


def angle(v: float, strength: float) -> float:
    if v == 0.0:
        return math.pi / 2.0
    return math.atan(math.sqrt(strength * (1.0 - v) / v))


def poibin(probabilities: list[float]) -> list[float]:
    law = [1.0]
    for probability in probabilities:
        out = [0.0] * (len(law) + 1)
        for degree, weight in enumerate(law):
            out[degree] += weight * (1.0 - probability)
            out[degree + 1] += weight * probability
        law = out
    return law


def count_affinity(left: list[float], right: list[float]) -> float:
    return sum(math.sqrt(x * y) for x, y in zip(left, right))


def configuration_affinity(left: list[float], right: list[float]) -> float:
    total = 0.0
    for bits in itertools.product((0, 1), repeat=len(left)):
        p = 1.0
        q = 1.0
        for bit, x, y in zip(bits, left, right):
            p *= x if bit else 1.0 - x
            q *= y if bit else 1.0 - y
        total += math.sqrt(p * q)
    return total


def random_orthogonal(size: int, rng: np.random.Generator) -> np.ndarray:
    matrix = rng.normal(size=(size, size))
    q, r = np.linalg.qr(matrix)
    signs = np.sign(np.diag(r))
    signs[signs == 0.0] = 1.0
    return q @ np.diag(signs)


def theta_matrix(matrix: np.ndarray, strength: float) -> np.ndarray:
    values, vectors = np.linalg.eigh(matrix)
    values[np.abs(values) < 1.0e-12] = 0.0
    values[np.abs(values - 1.0) < 1.0e-12] = 1.0
    transformed = np.array(
        [angle(float(max(0.0, min(1.0, x))), strength) for x in values]
    )
    return (vectors * transformed) @ vectors.T


def check_scalar_and_pushforward() -> tuple[int, float]:
    rng = random.Random(20261218)
    cases = 0
    largest_slack = 0.0
    fixtures = [
        ([0.0, 0.0, 1.0, 1.0], [0.0, 1.0, 0.0, 1.0]),
        ([0.0] * 6, [1.0] * 6),
        ([0.25] * 8, [0.25] * 8),
        ([1.0e-14, 0.3, 0.7, 1.0], [0.0, 0.31, 0.69, 1.0 - 1.0e-14]),
    ]
    for _ in range(1240):
        length = rng.randint(1, 8)
        left = sorted(rng.random() for _ in range(length))
        right = sorted(rng.random() for _ in range(length))
        fixtures.append((left, right))

    for strength in (1.0e-8, 1.0e-4, 0.03, 0.4, 1.0):
        for left_values, right_values in fixtures:
            left_values = sorted(left_values)
            right_values = sorted(right_values)
            left = [q_of(v, strength) for v in left_values]
            right = [q_of(v, strength) for v in right_values]
            nu = poibin(left)
            pi = poibin(right)
            c_count = count_affinity(nu, pi)
            c_configuration = configuration_affinity(left, right)
            c_product = math.prod(
                math.cos(angle(v, strength) - angle(w, strength))
                for v, w in zip(left_values, right_values)
            )
            angle_square = sum(
                (angle(v, strength) - angle(w, strength)) ** 2
                for v, w in zip(left_values, right_values)
            )
            h_count = 2.0 * (1.0 - c_count)
            h_product = 2.0 * (1.0 - c_product)
            assert c_count + TOL >= c_configuration
            assert abs(c_configuration - c_product) <= TOL
            assert h_count <= h_product + TOL
            assert h_product <= angle_square + TOL
            for v, w in zip(left_values, right_values):
                delta = angle(v, strength) - angle(w, strength)
                assert delta * delta <= (math.pi**2 / 4.0) * abs(
                    q_of(v, strength) - q_of(w, strength)
                ) + TOL
                assert delta * delta <= (
                    math.pi**2 / (4.0 * strength)
                ) * abs(v - w) + TOL
            largest_slack = max(largest_slack, angle_square - h_count)
            cases += 1
    return cases, largest_slack


def check_matrix_bound() -> tuple[int, float]:
    rng = np.random.default_rng(632018)
    cases = 0
    largest_ratio = 0.0
    for quartets in range(1, 8):
        size = 4 * quartets
        for repetition in range(80):
            strength = (1.0e-6, 0.002, 0.2, 1.0)[repetition % 4]
            if repetition % 10 == 0:
                v = np.linspace(0.0, 1.0, quartets)
                w = np.sort(np.linspace(1.0, 0.0, quartets))
            else:
                v = np.sort(rng.random(quartets))
                w = np.sort(rng.random(quartets))
            full_v = np.repeat(v, 4)
            full_w = np.repeat(w, 4)
            left_basis = random_orthogonal(size, rng)
            right_basis = random_orthogonal(size, rng)
            left_matrix = (left_basis * full_v) @ left_basis.T
            right_matrix = (right_basis * full_w) @ right_basis.T
            theta_left = theta_matrix(left_matrix, strength)
            theta_right = theta_matrix(right_matrix, strength)
            matrix_square = (
                float(np.linalg.norm(theta_left - theta_right, "fro") ** 2) / 4.0
            )
            spectral_square = sum(
                (angle(float(x), strength) - angle(float(y), strength)) ** 2
                for x, y in zip(v, w)
            )
            left_probability = [q_of(float(x), strength) for x in v]
            right_probability = [q_of(float(x), strength) for x in w]
            h_count = 2.0 * (
                1.0
                - count_affinity(
                    poibin(left_probability), poibin(right_probability)
                )
            )
            assert h_count <= spectral_square + 2.0e-10
            assert spectral_square <= matrix_square + 2.0e-9
            if matrix_square > 0.0:
                largest_ratio = max(largest_ratio, spectral_square / matrix_square)
            cases += 1
    return cases, largest_ratio


def main() -> None:
    scalar_cases, largest_slack = check_scalar_and_pushforward()
    matrix_cases, largest_ratio = check_matrix_bound()
    print("PASS bounded chiral-angle Hellinger comparison")
    print(f"pushforward and endpoint cases={scalar_cases}")
    print(f"noncommuting quartet-matrix cases={matrix_cases}")
    print(f"largest angle-minus-count slack={largest_slack:.12e}")
    print(f"largest spectral/matrix ratio={largest_ratio:.12f}")


if __name__ == "__main__":
    main()
