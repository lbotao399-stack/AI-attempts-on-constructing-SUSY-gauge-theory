#!/usr/bin/env python3
"""Finite checks for overlap_chiral_mark_budget_dec17.md."""

import numpy as np


def random_unitary(rng, size):
    matrix = rng.normal(size=(size, size)) + 1j * rng.normal(size=(size, size))
    unitary, triangular = np.linalg.qr(matrix)
    diagonal = np.diag(triangular)
    phase = np.where(abs(diagonal) > 0.0, diagonal / abs(diagonal), 1.0)
    return unitary @ np.diag(np.conj(phase))


def circle_matrix(rng, size, kernel_quartets=0):
    active = size - 4 * kernel_quartets
    answer = np.zeros((size, size), complex)
    if active:
        matrix = rng.normal(size=(active, active)) + 1j * rng.normal(
            size=(active, active)
        )
        hermitian = (matrix + matrix.conj().T) / 2.0
        answer[4 * kernel_quartets :, 4 * kernel_quartets :] = np.linalg.inv(
            np.eye(active) + 1j * hermitian
        )
    unitary = random_unitary(rng, size)
    return unitary @ answer @ unitary.conj().T


def mark(matrix):
    size = matrix.shape[0]
    return np.trace(
        np.eye(size) - (matrix + matrix.conj().T) / 2.0
    ).real / 4.0


def conditional_budget(matrices, probabilities, groups):
    size = matrices[0].shape[0]
    bias = 0.0
    variance = 0.0
    means = []
    for group in groups:
        weight = sum(probabilities[index] for index in group)
        mean = sum(
            probabilities[index] * matrices[index] for index in group
        ) / weight
        means.append(mean)
        bias += weight * np.linalg.norm(np.eye(size) - mean, "fro") ** 2
        variance += weight * sum(
            probabilities[index]
            * np.linalg.norm(matrices[index] - mean, "fro") ** 2
            for index in group
        ) / weight
    return bias, variance, means


def main():
    rng = np.random.default_rng(2026121704)
    size = 16
    matrices = [
        circle_matrix(rng, size, kernel_quartets=value)
        for value in (0, 0, 1, 0, 2, 0)
    ]
    raw = rng.random(len(matrices))
    probabilities = raw / np.sum(raw)

    for matrix in matrices:
        real = (matrix + matrix.conj().T) / 2.0
        assert np.linalg.norm(real - matrix.conj().T @ matrix) < 3.0e-13
        assert -1.0e-13 <= mark(matrix) <= size / 4.0 + 1.0e-13

    direct = sum(
        probability * mark(matrix)
        for probability, matrix in zip(probabilities, matrices)
    )

    fine_groups = ((0, 2), (1, 4, 5), (3,))
    fine_bias, fine_variance, fine_means = conditional_budget(
        matrices, probabilities, fine_groups
    )
    assert abs(direct - (fine_bias + fine_variance) / 4.0) < 2.0e-13

    coarse_groups = (tuple(range(len(matrices))),)
    coarse_bias, coarse_variance, coarse_means = conditional_budget(
        matrices, probabilities, coarse_groups
    )
    assert abs(direct - (coarse_bias + coarse_variance) / 4.0) < 2.0e-13

    coarse_mean = coarse_means[0]
    mean_increment = 0.0
    for group, fine_mean in zip(fine_groups, fine_means):
        group_weight = sum(probabilities[index] for index in group)
        mean_increment += group_weight * np.linalg.norm(
            fine_mean - coarse_mean, "fro"
        ) ** 2
    assert abs(coarse_variance - fine_variance - mean_increment) < 3.0e-13
    assert abs(fine_bias - coarse_bias - mean_increment) < 3.0e-13

    frame = random_unitary(rng, size)
    framed = [frame.conj().T @ matrix @ frame for matrix in matrices]
    frame_direct = sum(
        probability * mark(matrix)
        for probability, matrix in zip(probabilities, framed)
    )
    assert abs(frame_direct - direct) < 2.0e-13

    print(
        "chiral mark budget checks: PASS; circle/kernel identities, exact "
        "conditional budget, discarded-mean transfer, and frame invariance "
        "verified"
    )


if __name__ == "__main__":
    main()
