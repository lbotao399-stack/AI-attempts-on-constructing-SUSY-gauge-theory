#!/usr/bin/env python3
"""Complete-matrix checks for overlap_flat_first_variation_dec16.md."""

import itertools
import numpy as np


SIGMA = (
    np.array([[0, 1], [1, 0]], complex),
    np.array([[0, -1j], [1j, 0]], complex),
    np.array([[1, 0], [0, -1]], complex),
)
I2 = np.eye(2, dtype=complex)
I4 = np.eye(4, dtype=complex)
ZERO2 = np.zeros((2, 2), complex)


def block(a, b, c, d):
    return np.block([[a, b], [c, d]])


GAMMA = tuple(
    block(ZERO2, -1j * SIGMA[index], 1j * SIGMA[index], ZERO2)
    for index in range(3)
) + (block(ZERO2, I2, I2, ZERO2),)
GAMMA5 = GAMMA[0] @ GAMMA[1] @ GAMMA[2] @ GAMMA[3]


def su2_exp(coefficients):
    coefficients = np.asarray(coefficients, float)
    radius = np.linalg.norm(coefficients)
    if radius == 0.0:
        return I2.copy()
    direction = sum(coefficients[index] * SIGMA[index] for index in range(3))
    return np.cos(radius) * I2 + 1j * np.sin(radius) * direction / radius


def adjoint(link):
    return np.array([
        [
            0.5 * np.trace(
                SIGMA[a] @ link @ SIGMA[b] @ link.conj().T
            ).real
            for b in range(3)
        ]
        for a in range(3)
    ])


EXTENT = (2, 2, 2, 2)
SITES = tuple(itertools.product(*(range(value) for value in EXTENT)))
SITE_INDEX = {site: index for index, site in enumerate(SITES)}
DIMENSION = 12 * len(SITES)


def overlap(links):
    wilson = np.zeros((DIMENSION, DIMENSION), complex)
    for site in SITES:
        source = SITE_INDEX[site]
        source_slice = slice(12 * source, 12 * source + 12)
        wilson[source_slice, source_slice] += 3.0 * np.eye(12)
        for direction in range(4):
            target_site = list(site)
            target_site[direction] += 1
            boundary_sign = 1.0
            if target_site[direction] == EXTENT[direction]:
                target_site[direction] = 0
                if direction == 3:
                    boundary_sign = -1.0
            target = SITE_INDEX[tuple(target_site)]
            target_slice = slice(12 * target, 12 * target + 12)
            rotation = adjoint(links[(site, direction)])
            wilson[source_slice, target_slice] += (
                -boundary_sign
                * np.kron(rotation, (I4 - GAMMA[direction]) / 2.0)
            )
            wilson[target_slice, source_slice] += (
                -boundary_sign
                * np.kron(rotation.T, (I4 + GAMMA[direction]) / 2.0)
            )
    full_gamma5 = np.kron(
        np.eye(len(SITES)), np.kron(np.eye(3), GAMMA5)
    )
    hermitian = full_gamma5 @ wilson
    hermitian = (hermitian + hermitian.conj().T) / 2.0
    eigenvalues, eigenvectors = np.linalg.eigh(hermitian)
    assert np.min(np.abs(eigenvalues)) > 0.2
    sign = (
        eigenvectors
        @ np.diag(np.sign(eigenvalues))
        @ eigenvectors.conj().T
    )
    result = (np.eye(DIMENSION) + full_gamma5 @ sign) / 2.0
    return result


THETA = np.array((0.10, 0.13, 0.17, 1.2))
BACKGROUND = {
    (site, direction): su2_exp(
        (0.0, 0.0, THETA[direction] / EXTENT[direction])
    )
    for site in SITES
    for direction in range(4)
}


def perturbed(amplitudes, epsilon):
    return {
        key: su2_exp(epsilon * amplitudes[key]) @ BACKGROUND[key]
        for key in BACKGROUND
    }


def lowest_cluster():
    base = overlap(BACKGROUND)
    square = base.conj().T @ base
    values, vectors = np.linalg.eigh(square)
    value = values[0]
    cluster_size = int(np.sum(np.abs(values - value) < 2.0e-10))
    assert cluster_size == 8
    gap = values[cluster_size] - value
    assert gap > 0.02
    return value, gap, vectors[:, :cluster_size]


def derivative_block(amplitudes, epsilon, cluster):
    plus = overlap(perturbed(amplitudes, epsilon))
    minus = overlap(perturbed(amplitudes, -epsilon))
    plus_square = plus.conj().T @ plus
    minus_square = minus.conj().T @ minus
    derivative = (plus_square - minus_square) / (2.0 * epsilon)
    return cluster.conj().T @ derivative @ cluster


def random_non_toron():
    generator = np.random.default_rng(20261216)
    amplitudes = {
        key: generator.normal(size=3) / 5.0
        for key in BACKGROUND
    }
    for direction in range(4):
        mean_cartan = np.mean([
            amplitudes[(site, direction)][2] for site in SITES
        ])
        for site in SITES:
            amplitudes[(site, direction)][2] -= mean_cartan
    return amplitudes


def constant_cartan():
    return {
        key: np.array((0.0, 0.0, 0.2 if key[1] == 3 else 0.0))
        for key in BACKGROUND
    }


def main():
    value, gap, cluster = lowest_cluster()
    amplitudes = random_non_toron()
    norms = []
    for epsilon in (2.0e-3, 1.0e-3, 5.0e-4):
        norms.append(np.linalg.norm(
            derivative_block(amplitudes, epsilon, cluster), 2
        ))
    assert norms[1] < 0.30 * norms[0]
    assert norms[2] < 0.30 * norms[1]
    assert norms[2] < 2.0e-6

    toron_norm = np.linalg.norm(
        derivative_block(constant_cartan(), 5.0e-5, cluster), 2
    )
    assert toron_norm > 1.0e-3
    print(
        "flat first-variation checks: PASS; "
        f"v={value:.8f}; gap={gap:.8f}; "
        f"non-toron norms={norms}; toron norm={toron_norm:.8f}"
    )


if __name__ == "__main__":
    main()
