#!/usr/bin/env python3
"""Checks for compensated marks on flat SU(2) holonomies."""

from __future__ import annotations

import math

import numpy as np


TOLERANCE = 3.0e-12


def color_mark(cutoff: int, shift: np.ndarray) -> tuple[float, float, int]:
    labels = np.arange(-cutoff // 2, cutoff // 2, dtype=float)
    shifted = [labels + float(shift[mu]) for mu in range(4)]
    spatial_s2 = [np.sin(math.pi * shifted[mu] / cutoff) ** 2 for mu in range(3)]
    spatial_b2 = [np.sin(2.0 * math.pi * shifted[mu] / cutoff) ** 2 for mu in range(3)]
    total = 0.0
    minimum_v = 1.0
    zero_quartets = 0
    for temporal in shifted[3]:
        q = (
            spatial_s2[0][:, None, None]
            + spatial_s2[1][None, :, None]
            + spatial_s2[2][None, None, :]
            + math.sin(math.pi * temporal / cutoff) ** 2
        )
        b2 = (
            spatial_b2[0][:, None, None]
            + spatial_b2[1][None, :, None]
            + spatial_b2[2][None, None, :]
            + math.sin(2.0 * math.pi * temporal / cutoff) ** 2
        )
        a = -1.0 + 2.0 * q
        radius = np.sqrt(a * a + b2)
        v = (1.0 + a / radius) / 2.0
        mass2 = 1.0 / (4.0 * cutoff * cutoff)
        response = mass2 * (1.0 - v) / (v + mass2 * (1.0 - v))
        total += 3.0 * float(np.sum(response * response / (1.0 + 3.0 * response)))
        minimum_v = min(minimum_v, float(np.min(v)))
        zero_quartets += int(np.count_nonzero(v <= TOLERANCE))
    return total, minimum_v, zero_quartets


def flat_mark(cutoff: int, theta: np.ndarray) -> tuple[float, list[float], int]:
    neutral = np.array([0.0, 0.0, 0.0, 0.5])
    angle_shift = theta / math.pi
    plus = neutral + angle_shift
    minus = neutral - angle_shift
    values = []
    minimums = []
    zeros = 0
    for shift in (neutral, plus, minus):
        value, minimum, count = color_mark(cutoff, shift)
        values.append(value)
        minimums.append(minimum)
        zeros += count
    return sum(values), minimums, zeros


def check_identity_reduction() -> int:
    checks = 0
    for cutoff in (8, 12, 16, 24, 32):
        total, minimums, zeros = flat_mark(cutoff, np.zeros(4))
        one_color, minimum, one_zero = color_mark(
            cutoff, np.array([0.0, 0.0, 0.0, 0.5])
        )
        assert abs(total - 3.0 * one_color) <= TOLERANCE * max(1.0, total)
        assert all(abs(x - minimum) <= TOLERANCE for x in minimums)
        assert zeros == 3 * one_zero == 0
        checks += 4
    return checks


def check_resonance() -> tuple[int, list[tuple[int, float, int]]]:
    checks = 0
    rows = []
    theta = np.array([0.0, 0.0, 0.0, math.pi / 2.0])
    for cutoff in (8, 12, 16, 24, 32, 48):
        total, minimums, zeros = flat_mark(cutoff, theta)
        assert zeros == 2
        assert minimums[1] <= TOLERANCE and minimums[2] <= TOLERANCE
        assert total >= 1.5 - TOLERANCE
        rows.append((cutoff, total, zeros))
        checks += 4
    return checks, rows


def check_shifted_family() -> tuple[int, float]:
    rng = np.random.default_rng(659305)
    checks = 0
    largest_ratio = 0.0
    for cutoff in (8, 12, 16, 24, 32):
        for _ in range(24):
            theta = rng.uniform(-math.pi, math.pi, size=4)
            total, _, _ = flat_mark(cutoff, theta)
            ratio = total / (1.0 + math.log(cutoff))
            largest_ratio = max(largest_ratio, ratio)
            assert total >= 0.0
            assert ratio < 1.0
            checks += 2
    return checks, largest_ratio


def check_shifted_shells() -> tuple[int, float]:
    rng = np.random.default_rng(305659)
    checks = 0
    largest_normalized_count = 0.0
    for cutoff in (8, 12, 16, 24):
        labels = np.arange(-cutoff // 2, cutoff // 2, dtype=float)
        for _ in range(12):
            shift = rng.uniform(-1.5, 1.5, size=4)
            centered = [
                ((labels + shift[mu] + cutoff / 2.0) % cutoff) - cutoff / 2.0
                for mu in range(4)
            ]
            norm = np.sqrt(
                centered[0][:, None, None, None] ** 2
                + centered[1][None, :, None, None] ** 2
                + centered[2][None, None, :, None] ** 2
                + centered[3][None, None, None, :] ** 2
            )
            shell = np.floor(norm).astype(int)
            counts = np.bincount(shell.ravel())
            for radius, count in enumerate(counts):
                normalized = float(count) / (1.0 + radius) ** 3
                largest_normalized_count = max(largest_normalized_count, normalized)
                assert normalized <= 100.0
                checks += 1
    return checks, largest_normalized_count


def main() -> None:
    identity_checks = check_identity_reduction()
    resonance_checks, rows = check_resonance()
    shifted_checks, largest_ratio = check_shifted_family()
    shell_checks, largest_shell_count = check_shifted_shells()
    print("PASS compensated flat-holonomy overlap")
    print(
        "finite check groups="
        f"{identity_checks + resonance_checks + shifted_checks + shell_checks}"
    )
    print(f"identity groups={identity_checks}")
    print(f"resonance groups={resonance_checks}")
    print(f"shifted-family groups={shifted_checks}")
    print(f"shifted-shell groups={shell_checks}")
    print(f"largest Q/(1+logN)={largest_ratio:.12f}")
    print(f"largest shifted shell count/(1+j)^3={largest_shell_count:.12f}")
    for cutoff, value, zeros in rows:
        print(f"N={cutoff:2d} Q_resonant={value:.12f} zero_quartets={zeros}")


if __name__ == "__main__":
    main()
