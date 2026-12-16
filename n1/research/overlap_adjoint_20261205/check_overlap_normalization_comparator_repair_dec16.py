#!/usr/bin/env python3
"""Independent checks for overlap_normalization_comparator_repair_dec16.md."""

import math

import numpy as np


def alias_vector(momentum, width):
    aliases = 2.0 * math.pi * np.arange(width) / width
    grids = np.meshgrid(*[value + aliases for value in momentum], indexing="ij")
    filters = []
    for grid in grids:
        denominator = np.sin(grid / 2.0)
        with np.errstate(divide="ignore", invalid="ignore"):
            filters.append(
                np.where(
                    np.abs(denominator) < 1.0e-300,
                    1.0,
                    (np.sin(width * grid / 2.0) / (width * denominator)) ** 2,
                )
            )
    weight = filters[0] * filters[1] * filters[2] * filters[3]
    sine = [np.sin(grid) for grid in grids]
    wilson = sum(1.0 - np.cos(grid) for grid in grids) - 1.0
    sine_square = sum(value * value for value in sine)
    radius = np.sqrt(wilson * wilson + sine_square)
    with np.errstate(divide="ignore", invalid="ignore"):
        inverse = np.where(
            wilson > 0.0,
            1.0 / (radius + wilson),
            np.where(sine_square > 0.0, (radius - wilson) / sine_square, 0.0),
        )
    scalar = float(weight.sum())
    vector = np.array([(weight * inverse * value).sum() for value in sine])
    assert abs(scalar - 1.0) < 1.0e-9
    return vector


def low_singular_values(width, angles):
    size = 32 * width
    reduced_size = 32
    reduced_period = 2.0 * math.pi / width
    radius_cut = 5.0 * math.pi / size
    temporal = (2 * np.arange(reduced_size) + 1) * math.pi / size
    spatial = 2 * math.pi * np.arange(reduced_size) / size
    values = []
    factor = 2.0 / (width + 1.0)
    for charge in (-1, 0, 1):
        shifts = [2.0 * charge * angle / size for angle in angles]
        distances = [
            np.abs((momenta + shift + reduced_period / 2.0) % reduced_period
                   - reduced_period / 2.0)
            for momenta, shift in zip((temporal, spatial, spatial, spatial), shifts)
        ]
        mesh = np.meshgrid(*distances, indexing="ij")
        radius = np.sqrt(sum(value * value for value in mesh))
        for index in zip(*np.nonzero(radius < radius_cut)):
            momentum = [
                momenta[index[direction]] + shifts[direction]
                for direction, momenta in enumerate((temporal, spatial, spatial, spatial))
            ]
            vector = alias_vector(momentum, width)
            values.append((1.0 + factor * factor * float(vector @ vector)) ** -0.5)
    complement_floor = (
        1.0 + factor * factor * (1.0 + math.pi / radius_cut) ** 2
    ) ** -0.5
    return np.sort(np.array(values)), complement_floor


def check_spatial_toron_counterexample():
    expected = {3: 2.30e-4, 9: 2.53e-4, 27: 2.21e-4}
    threshold = (1.0 / 97.0) ** 2 / 16.0
    assert math.isclose(threshold, 6.642576256775428e-6, rel_tol=2.0e-14)
    for width in (3, 9, 27):
        reference, floor = low_singular_values(width, (0.0, 0.0, 0.0, 0.0))
        toron, _ = low_singular_values(width, (0.0, 0.1, 0.0, 0.0))
        count = min(int((reference < floor).sum()), int((toron < floor).sum()))
        mirsky = 4.0 * float(((reference[:count] - toron[:count]) ** 2).sum())
        assert mirsky >= 0.95 * expected[width]
        assert mirsky > 30.0 * threshold
        print(
            f"c={width}: partial Mirsky HS^2={mirsky:.8e}, "
            f"old threshold={threshold:.8e}, low modes={count}"
        )


def check_normal_form():
    generator = np.random.default_rng(20261216)
    fine_dimension = 16
    coarse_dimension = 4
    chirality = np.diag([1.0] * 8 + [-1.0] * 8)
    hermitian = generator.normal(size=(fine_dimension, fine_dimension))
    hermitian = hermitian + 1j * generator.normal(size=hermitian.shape)
    hermitian = (hermitian + hermitian.conj().T) / 2.0
    eigenvalues, eigenvectors = np.linalg.eigh(hermitian)
    sign = eigenvectors @ np.diag(np.sign(eigenvalues)) @ eigenvectors.conj().T
    overlap = (np.eye(fine_dimension) + chirality @ sign) / 2.0

    coarse = np.zeros((coarse_dimension, fine_dimension), dtype=complex)
    for row, column in ((0, 0), (2, 8)):
        random = generator.normal(size=(8, 2)) + 1j * generator.normal(size=(8, 2))
        orthonormal, _ = np.linalg.qr(random)
        coarse[row:row + 2, column:column + 8] = orthonormal.conj().T

    alpha = 1.0
    reduced = alpha / (1.0 + alpha)
    inverse = np.linalg.inv(overlap)
    assert np.linalg.norm((inverse + inverse.conj().T) / 2.0 - np.eye(fine_dimension)) < 1.0e-11
    terminal = overlap + alpha * coarse.conj().T @ coarse
    quadratic = (1.0 + alpha) * (
        np.eye(coarse_dimension)
        - alpha * coarse @ np.linalg.inv(terminal) @ coarse.conj().T
    )
    imaginary = coarse @ ((inverse - inverse.conj().T) / (2.0j)) @ coarse.conj().T
    normal = np.linalg.inv(np.eye(coarse_dimension) + 1.0j * reduced * imaginary)
    assert np.linalg.norm(quadratic - normal) < 1.0e-11
    least = np.linalg.svd(quadratic, compute_uv=False).min()
    predicted = (1.0 + reduced * reduced * np.linalg.norm(imaginary, 2) ** 2) ** -0.5
    assert abs(least - predicted) < 1.0e-12


def main():
    check_normal_form()
    check_spatial_toron_counterexample()
    print("overlap normalization comparator-repair checks: PASS")


if __name__ == "__main__":
    main()
