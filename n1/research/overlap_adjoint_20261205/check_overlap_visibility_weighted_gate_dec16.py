#!/usr/bin/env python3
"""Finite checks for the exact visibility-weighted terminal gate.

This checks algebraic identities only.  It does not sample the interacting
gauge law and cannot establish the uniform probabilistic supplier.
"""

from fractions import Fraction
import math

import numpy as np


def random_overlap(rng: np.random.Generator, size: int) -> np.ndarray:
    """Return D=(1+gamma sign(H))/2 with the overlap circle identity."""
    half = size // 2
    gamma = np.diag(np.r_[np.ones(half), -np.ones(half)])
    matrix = rng.normal(size=(size, size)) + 1j * rng.normal(size=(size, size))
    hermitian = matrix + matrix.conj().T
    values, vectors = np.linalg.eigh(hermitian)
    sign_h = (vectors * np.where(values >= 0.0, 1.0, -1.0)) @ vectors.conj().T
    return (np.eye(size) + gamma @ sign_h) / 2.0


def random_coisometry(
    rng: np.random.Generator, rows: int, columns: int
) -> np.ndarray:
    matrix = rng.normal(size=(columns, rows)) + 1j * rng.normal(
        size=(columns, rows)
    )
    isometry, _ = np.linalg.qr(matrix)
    return isometry.conj().T


def block_visibility(block: int, momentum: tuple[float, ...]) -> float:
    answer = 1.0
    for component in momentum:
        if abs(component) < 1.0e-14:
            factor = 1.0
        else:
            factor = math.sin(block * component / 2.0) / (
                block * math.sin(component / 2.0)
            )
        answer *= factor * factor
    return answer


def check_matrix_identities() -> None:
    rng = np.random.default_rng(20261216)
    strength = 0.37
    checked = 0
    attempts = 0
    while checked < 30 and attempts < 300:
        attempts += 1
        overlap = random_overlap(rng, 16)
        if np.linalg.svd(overlap, compute_uv=False)[-1] < 2.0e-3:
            continue
        source = random_coisometry(rng, 6, 16)
        source_projection = source.conj().T @ source
        inverse = np.linalg.inv(overlap)
        kernel = inverse - np.eye(16)

        assert np.linalg.norm(kernel + kernel.conj().T) < 2.0e-9
        assert np.linalg.norm((inverse - inverse.conj().T) / (2.0j) + 1.0j * kernel) < 2.0e-9

        direct_sum = np.linalg.norm(source @ kernel, "fro") ** 2
        values, vectors = np.linalg.eigh(overlap.conj().T @ overlap)
        spectral_sum = 0.0
        for value, vector in zip(values, vectors.T):
            if 1.0e-10 < value < 1.0 - 1.0e-10:
                visibility = np.vdot(vector, source_projection @ vector).real
                spectral_sum += (1.0 - value) * visibility / value
        assert abs(direct_sum - spectral_sum) <= 2.0e-8 * max(1.0, direct_sum)

        terminal_y = source @ ((inverse - inverse.conj().T) / (2.0j)) @ source.conj().T
        terminal = np.linalg.inv(np.eye(6) + 1.0j * strength * terminal_y)
        weighted_sum = strength * strength * spectral_sum
        terminal_norm = np.linalg.norm(terminal_y, 2)
        least = np.linalg.svd(terminal, compute_uv=False)[-1]
        assert strength * strength * terminal_norm * terminal_norm <= weighted_sum + 2.0e-9
        assert least + 2.0e-9 >= 1.0 / math.sqrt(1.0 + weighted_sum)
        checked += 1
    assert checked == 30


def check_probability_bookkeeping() -> None:
    kernel_probability = Fraction(1, 10)
    expected_sum_off_kernel = Fraction(3, 10) * Fraction(1, 4) + Fraction(
        6, 10
    ) * Fraction(1, 16)
    lower_bound = 1 - kernel_probability - expected_sum_off_kernel
    assert expected_sum_off_kernel == Fraction(9, 80)
    assert lower_bound == Fraction(63, 80)
    actual_good_probability = Fraction(9, 10)
    assert actual_good_probability >= lower_bound


def check_flat_filter() -> None:
    size = 96
    block = 3
    low = block_visibility(block, (math.pi / size, 0.0, 0.0, 0.0))
    alias = block_visibility(block, (2.0 * math.pi / block, 0.0, 0.0, 0.0))
    assert low > 0.99
    assert alias < 1.0e-28


if __name__ == "__main__":
    check_matrix_identities()
    check_probability_bookkeeping()
    check_flat_filter()
    print("PASS: visibility identities, probability bookkeeping, and flat filter")
