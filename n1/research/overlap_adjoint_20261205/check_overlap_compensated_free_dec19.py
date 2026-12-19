#!/usr/bin/env python3
"""Checks for the compensated free thermal overlap mark."""

from __future__ import annotations

import math

import numpy as np


TOLERANCE = 2.0e-12


def one_slice(cutoff: int, temporal_index: int) -> tuple[float, int, float, float]:
    spatial = np.arange(-cutoff // 2, cutoff // 2, dtype=float)
    temporal = temporal_index + 0.5
    p1 = 2.0 * math.pi * spatial / cutoff
    p4 = 2.0 * math.pi * temporal / cutoff
    s2 = np.sin(p1 / 2.0) ** 2
    sin2 = np.sin(p1) ** 2
    q = (
        s2[:, None, None]
        + s2[None, :, None]
        + s2[None, None, :]
        + math.sin(p4 / 2.0) ** 2
    )
    b2 = (
        sin2[:, None, None]
        + sin2[None, :, None]
        + sin2[None, None, :]
        + math.sin(p4) ** 2
    )
    a = -1.0 + 2.0 * q
    radius = np.sqrt(a * a + b2)
    v = (1.0 + a / radius) / 2.0
    mass2 = 1.0 / (4.0 * cutoff * cutoff)
    response = mass2 * (1.0 - v) / (v + mass2 * (1.0 - v))
    compensated = 9.0 * float(np.sum(response * response / (1.0 + 3.0 * response)))

    assert np.all(v + TOLERANCE >= q / 8.0)
    small = q <= 0.25
    assert np.all(v[small] <= 4.0 * q[small] + TOLERANCE)

    k1 = spatial
    k_squared = (
        k1[:, None, None] ** 2
        + k1[None, :, None] ** 2
        + k1[None, None, :] ** 2
        + temporal**2
    )
    response_bound = np.minimum(1.0, 1.0 / (2.0 * k_squared))
    assert np.all(response <= response_bound + TOLERANCE)
    return compensated, v.size, float(np.min(v - q / 8.0)), float(
        np.min(4.0 * q[small] - v[small]) if np.any(small) else math.inf
    )


def exact_mark(cutoff: int) -> tuple[float, int, float, float]:
    total = 0.0
    slots = 0
    lower_margin = math.inf
    upper_margin = math.inf
    for temporal_index in range(-cutoff // 2, cutoff // 2):
        value, count, low, high = one_slice(cutoff, temporal_index)
        total += value
        slots += count
        lower_margin = min(lower_margin, low)
        upper_margin = min(upper_margin, high)
    assert slots == cutoff**4
    return total, slots, lower_margin, upper_margin


def check_symbol_and_asymptotic() -> tuple[int, list[tuple[int, float, float]], float, float]:
    cases = 0
    rows: list[tuple[int, float, float]] = []
    smallest_lower = math.inf
    smallest_upper = math.inf
    coefficient = 9.0 / (8.0 * math.pi**2)
    for cutoff in (8, 12, 16, 24, 32, 40, 48):
        value, slots, low, high = exact_mark(cutoff)
        assert value > 0.0
        assert slots == cutoff**4
        ratio = value / math.log(cutoff)
        rows.append((cutoff, value, ratio))
        smallest_lower = min(smallest_lower, low)
        smallest_upper = min(smallest_upper, high)
        cases += slots * 3 + 3
    # The finite grids approach the positive continuum coefficient slowly;
    # the last grid must be closer than the first.
    assert abs(rows[-1][2] - coefficient) < abs(rows[0][2] - coefficient)
    return cases, rows, smallest_lower, smallest_upper


def check_quartet_identity() -> int:
    rng = np.random.default_rng(658305)
    checks = 0
    for _ in range(10000):
        first = float(rng.uniform(0.0, 1.0))
        doubled = 4.0 * first / (1.0 + 3.0 * first)
        difference = first - doubled / 4.0
        exact = 3.0 * first * first / (1.0 + 3.0 * first)
        assert abs(difference - exact) <= TOLERANCE
        checks += 1
    return checks


def main() -> None:
    symbol_cases, rows, lower_margin, upper_margin = check_symbol_and_asymptotic()
    quartet_checks = check_quartet_identity()
    print("PASS compensated free thermal overlap")
    print(f"scalar grid inequalities/checks={symbol_cases + quartet_checks}")
    print(f"symbol-grid scalar checks={symbol_cases}")
    print(f"quartet identities={quartet_checks}")
    print(f"smallest v-q/8 margin={lower_margin:.12e}")
    print(f"smallest 4q-v margin={upper_margin:.12e}")
    print(f"target coefficient={9.0 / (8.0 * math.pi**2):.12f}")
    for cutoff, value, ratio in rows:
        print(f"N={cutoff:2d} Q_free={value:.12f} Q_free/logN={ratio:.12f}")


if __name__ == "__main__":
    main()
