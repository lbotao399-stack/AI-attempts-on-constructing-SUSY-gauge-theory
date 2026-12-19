#!/usr/bin/env python3
"""Checks for the one-power chiral mark reduction."""

from __future__ import annotations

import math

import numpy as np


TOLERANCE = 3.0e-12


def mark(v: np.ndarray, mass: float) -> np.ndarray:
    return mass * mass * (1.0 - v) / (v + mass * mass * (1.0 - v))


def check_single_mass_trace() -> tuple[int, float]:
    rng = np.random.default_rng(305656)
    cases = 0
    smallest_margin = math.inf
    for cutoff in (4, 8, 16, 32, 96, 288):
        mass = 1.0 / (2.0 * cutoff)
        for size in (1, 3, 17, 101, 997):
            for _ in range(30):
                v = np.concatenate(
                    (
                        10.0 ** rng.uniform(-16.0, -1.0, size=size),
                        rng.uniform(0.0, 1.0, size=size),
                    )
                )
                trace = 4.0 * float(np.sum((1.0 + 4.0 * cutoff**2 * v) ** -2))
                bound = 16.0 * float(np.sum(mark(v, mass))) + 3.0
                assert trace <= bound + TOLERANCE
                smallest_margin = min(smallest_margin, bound - trace)
                cases += 1
    return cases, smallest_margin


def check_pointwise_split() -> tuple[int, float]:
    cases = 0
    smallest_margin = math.inf
    for cutoff in range(2, 200):
        mass = 1.0 / (2.0 * cutoff)
        for numerator in range(0, 1001):
            v = numerator / 1000.0
            response = float(mark(np.array([v]), mass)[0])
            trace_factor = (1.0 + 4.0 * cutoff**2 * v) ** -2
            if v <= 0.5:
                margin = 4.0 * response - trace_factor
                assert margin >= -TOLERANCE
            else:
                margin = (1.0 + 2.0 * cutoff**2) ** -2 - trace_factor
                assert margin >= -TOLERANCE
            smallest_margin = min(smallest_margin, margin)
            cases += 1
    return cases, smallest_margin


def check_log_derivative_and_pressure() -> tuple[int, float]:
    rng = np.random.default_rng(654305)
    cases = 0
    smallest_margin = math.inf
    for mass in (1.0 / 64.0, 1.0 / 16.0, 0.125, 0.25, 0.5):
        for size in (1, 4, 19, 73):
            for _ in range(80):
                v = 10.0 ** rng.uniform(-14.0, 0.0, size=size)
                response = mark(v, mass)
                log_ratio = np.log1p(mass * mass * (1.0 - v) / v)
                assert np.all(response <= log_ratio + TOLERANCE)
                analytic = float(np.sum(response))
                step = mass * 1.0e-6
                plus = float(
                    np.sum(np.log((v + (mass + step) ** 2 * (1.0 - v)) / v))
                )
                minus = float(
                    np.sum(np.log((v + (mass - step) ** 2 * (1.0 - v)) / v))
                )
                derivative_half = (mass / 2.0) * (plus - minus) / (2.0 * step)
                assert abs(analytic - derivative_half) <= 2.0e-7 * max(1.0, analytic)
                smallest_margin = min(
                    smallest_margin, float(np.min(log_ratio - response))
                )
                cases += 2
    return cases, smallest_margin


def check_general_count() -> tuple[int, float]:
    rng = np.random.default_rng(656305)
    cases = 0
    smallest_margin = math.inf
    for mass in (1.0 / 128.0, 1.0 / 32.0, 0.125, 0.25, 0.5):
        for size in (1, 7, 31, 257):
            for _ in range(100):
                v = rng.uniform(0.0, 1.0, size=size)
                quartet_count = int(np.count_nonzero(v <= mass * mass))
                complete_count = 4 * quartet_count
                bound = (28.0 / 3.0) * float(np.sum(mark(v, mass)))
                assert complete_count <= bound + TOLERANCE
                smallest_margin = min(smallest_margin, bound - complete_count)
                cases += 1
    return cases, smallest_margin


def main() -> None:
    trace_cases, trace_margin = check_single_mass_trace()
    split_cases, split_margin = check_pointwise_split()
    derivative_cases, pressure_margin = check_log_derivative_and_pressure()
    count_cases, count_margin = check_general_count()
    total = trace_cases + split_cases + derivative_cases + count_cases
    print("PASS one-power chiral mark gate")
    print(f"assertion families={total}")
    print(f"single-mass trace cases={trace_cases}")
    print(f"pointwise split cases={split_cases}")
    print(f"log-derivative/pressure cases={derivative_cases}")
    print(f"general count cases={count_cases}")
    print(f"smallest trace margin={trace_margin:.12e}")
    print(f"smallest split margin={split_margin:.12e}")
    print(f"smallest pressure margin={pressure_margin:.12e}")
    print(f"smallest count margin={count_margin:.12e}")


if __name__ == "__main__":
    main()
