#!/usr/bin/env python3
"""Checks for overlap_fine_gap_mark_dec16.md."""

import itertools
import math

import numpy as np


def overlap_singular(momentum):
    sine_square = sum(math.sin(value) ** 2 for value in momentum)
    wilson = sum(1.0 - math.cos(value) for value in momentum) - 1.0
    radius = math.sqrt(wilson * wilson + sine_square)
    if radius == 0.0:
        return 0.0
    return math.sqrt(max(0.0, (radius + wilson) / (2.0 * radius)))


def flat_minimum(size, theta, spatial_angles):
    minimum = 1.0
    for charge in (-1, 0, 1):
        shifts = [2.0 * charge * theta / size]
        shifts.extend(2.0 * charge * value / size for value in spatial_angles)
        temporal = [
            (2 * index + 1) * math.pi / size + shifts[0]
            for index in range(size)
        ]
        spatial = [
            [
                2.0 * math.pi * index / size + shifts[direction + 1]
                for index in range(size)
            ]
            for direction in range(3)
        ]
        for momentum in itertools.product(temporal, *spatial):
            minimum = min(minimum, overlap_singular(momentum))
    return minimum


def check_flat_bound():
    lower = math.pi / 3.0
    constant = 2.0 * lower / (
        math.pi * math.sqrt(2.0 * math.sqrt(5.0) * (math.sqrt(5.0) + 1.0))
    )
    assert math.isclose(constant, 0.17524370403971118, rel_tol=2.0e-15)
    angles = (
        (0.0, 0.0, 0.0),
        (0.2, 0.7, 1.1),
        (math.pi / 2.0, math.pi / 3.0, math.pi / 5.0),
    )
    safe_temporal = (0.0, math.pi / 8.0, math.pi)
    for size in (8, 12, 16):
        for theta in safe_temporal:
            assert abs(math.pi - 2.0 * theta) >= lower
            for spatial in angles:
                scaled = size * flat_minimum(size, theta, spatial)
                assert scaled + 2.0e-13 >= constant
        resonant = flat_minimum(size, math.pi / 2.0, (0.0, 0.0, 0.0))
        assert resonant < 2.0e-8


def check_terminal_compression():
    generator = np.random.default_rng(20261216)
    fine_dimension = 16
    coarse_dimension = 4
    chirality = np.diag([1.0] * 8 + [-1.0] * 8)
    for _ in range(20):
        hermitian = generator.normal(size=(fine_dimension, fine_dimension))
        hermitian = hermitian + 1j * generator.normal(size=hermitian.shape)
        hermitian = (hermitian + hermitian.conj().T) / 2.0
        eigenvalues, eigenvectors = np.linalg.eigh(hermitian)
        sign = eigenvectors @ np.diag(np.sign(eigenvalues)) @ eigenvectors.conj().T
        overlap = (np.eye(fine_dimension) + chirality @ sign) / 2.0
        singular = np.linalg.svd(overlap, compute_uv=False).min()

        coarse = np.zeros((coarse_dimension, fine_dimension), dtype=complex)
        for row, column in ((0, 0), (2, 8)):
            random = (
                generator.normal(size=(8, 2))
                + 1j * generator.normal(size=(8, 2))
            )
            orthonormal, _ = np.linalg.qr(random)
            coarse[row:row + 2, column:column + 8] = orthonormal.conj().T

        inverse = np.linalg.inv(overlap)
        imaginary = coarse @ (
            (inverse - inverse.conj().T) / (2.0j)
        ) @ coarse.conj().T
        assert np.linalg.norm(imaginary, 2) <= 1.0 / singular + 2.0e-10


def check_scale_constant():
    for size in (96, 288, 864, 2592):
        width = size // 32
        reduced = 2.0 / (width + 1.0)
        assert reduced * size < 64.0


def main():
    check_scale_constant()
    check_terminal_compression()
    check_flat_bound()
    print("overlap fine-gap mark checks: PASS")


if __name__ == "__main__":
    main()
