#!/usr/bin/env python3
"""Finite checks for the fixed reduced-strength terminal-mark reduction."""

import math

import numpy as np


def mark(matrix: np.ndarray) -> float:
    """Return Tr[g(|matrix|)]/4 for Hermitian matrix and g(t)=t^2/(1+t^2)."""
    values = np.linalg.eigvalsh(matrix)
    return float(np.sum(values * values / (1.0 + values * values)) / 4.0)


def random_overlap(rng: np.random.Generator, size: int) -> np.ndarray:
    half = size // 2
    chirality = np.diag(np.r_[np.ones(half), -np.ones(half)])
    raw = rng.normal(size=(size, size)) + 1.0j * rng.normal(size=(size, size))
    hermitian = raw + raw.conj().T
    values, vectors = np.linalg.eigh(hermitian)
    sign_h = (vectors * np.where(values >= 0.0, 1.0, -1.0)) @ vectors.conj().T
    return (np.eye(size) + chirality @ sign_h) / 2.0


def random_coisometry(
    rng: np.random.Generator, rows: int, columns: int
) -> np.ndarray:
    raw = rng.normal(size=(columns, rows)) + 1.0j * rng.normal(
        size=(columns, rows)
    )
    isometry, _ = np.linalg.qr(raw)
    return isometry.conj().T


def check_mark_identity() -> None:
    rng = np.random.default_rng(20261216)
    for _ in range(50):
        raw = rng.normal(size=(12, 12)) + 1.0j * rng.normal(size=(12, 12))
        hermitian = (raw + raw.conj().T) / 2.0
        terminal = np.linalg.inv(np.eye(12) + 1.0j * hermitian)
        by_terminal = np.trace(
            np.eye(12) - (terminal + terminal.conj().T) / 2.0
        ).real / 4.0
        assert abs(by_terminal - mark(hermitian)) < 2.0e-12


def check_complete_overlap_identity() -> None:
    rng = np.random.default_rng(612)
    checked = 0
    attempts = 0
    while checked < 30 and attempts < 300:
        attempts += 1
        overlap = random_overlap(rng, 16)
        if np.linalg.svd(overlap, compute_uv=False)[-1] < 2.0e-3:
            continue
        source = random_coisometry(rng, 8, 16)
        inverse = np.linalg.inv(overlap)
        projected_imaginary = source @ (
            (inverse - inverse.conj().T) / (2.0j)
        ) @ source.conj().T
        reduced = 0.013
        strength = 0.41
        terminal = np.linalg.inv(
            np.eye(8) + 1.0j * reduced * strength * projected_imaginary
        )
        terminal_mark = np.trace(
            np.eye(8) - (terminal + terminal.conj().T) / 2.0
        ).real / 4.0
        assert abs(
            terminal_mark - mark(reduced * strength * projected_imaginary)
        ) < 3.0e-11
        checked += 1
    assert checked == 30


def check_lipschitz_bound() -> None:
    rng = np.random.default_rng(19122026)
    lipschitz = 9.0 / (8.0 * math.sqrt(3.0))
    for _ in range(100):
        first = rng.normal(size=(12, 12)) + 1.0j * rng.normal(size=(12, 12))
        second = rng.normal(size=(12, 12)) + 1.0j * rng.normal(size=(12, 12))
        first = (first + first.conj().T) / 8.0
        second = (second + second.conj().T) / 8.0
        trace_norm = np.sum(np.linalg.svd(first - second, compute_uv=False))
        assert abs(mark(first) - mark(second)) <= lipschitz * trace_norm / 4.0 + 1.0e-12


def check_flat_margin_and_constants() -> None:
    terminal_quartets = 3 * 32**4
    h = math.pi / 3.0
    a_h = 2.0 * h / (
        math.pi * math.sqrt(2.0 * math.sqrt(5.0) * (math.sqrt(5.0) + 1.0))
    )
    k_h = 64.0 / a_h
    reduced_strength = a_h / (256.0 * math.sqrt(terminal_quartets))
    coefficient = 9.0 * a_h / (4096.0 * math.sqrt(3.0))
    assert abs(terminal_quartets * (reduced_strength * k_h) ** 2 - 1.0 / 16.0) < 1.0e-15
    assert 3.85e-7 < reduced_strength < 3.87e-7
    assert 2.22e-4 < coefficient < 2.23e-4

    rng = np.random.default_rng(42)
    raw = rng.normal(size=(16, 16)) + 1.0j * rng.normal(size=(16, 16))
    flat = (raw + raw.conj().T) / 2.0
    flat *= k_h / np.linalg.norm(flat, 2)
    scaled = reduced_strength * flat
    finite_l = scaled.shape[0] / 4.0
    assert mark(scaled) <= finite_l * (reduced_strength * k_h) ** 2 + 1.0e-14


def check_conditional_variance() -> None:
    rng = np.random.default_rng(305)
    matrices = []
    keys = []
    weights = []
    comparators = {}
    for group in range(4):
        comparator_raw = rng.normal(size=(6, 6)) + 1.0j * rng.normal(size=(6, 6))
        comparator = (comparator_raw + comparator_raw.conj().T) / 10.0
        comparators[group] = comparator
        for _ in range(7):
            noise = rng.normal(size=(6, 6)) + 1.0j * rng.normal(size=(6, 6))
            matrices.append(comparator + (noise + noise.conj().T) / 20.0)
            keys.append(group)
            weights.append(0.2 + 0.2 * group)

    total = 0.0
    conditional_variance = 0.0
    discarded_mean = 0.0
    for group in range(4):
        indices = [index for index, key in enumerate(keys) if key == group]
        mean = sum(matrices[index] for index in indices) / len(indices)
        weight = weights[indices[0]]
        for index in indices:
            total += weight * np.linalg.norm(
                matrices[index] - comparators[group], "fro"
            ) ** 2
            conditional_variance += weight * np.linalg.norm(
                matrices[index] - mean, "fro"
            ) ** 2
            discarded_mean += weight * np.linalg.norm(
                mean - comparators[group], "fro"
            ) ** 2
    assert abs(total - conditional_variance - discarded_mean) < 2.0e-12


if __name__ == "__main__":
    check_mark_identity()
    check_complete_overlap_identity()
    check_lipschitz_bound()
    check_flat_margin_and_constants()
    check_conditional_variance()
    print("PASS: mark identity, flat margin, rank cancellation, and conditional variance")
