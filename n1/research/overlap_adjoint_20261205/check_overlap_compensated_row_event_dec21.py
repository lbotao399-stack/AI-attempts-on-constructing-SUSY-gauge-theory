#!/usr/bin/env python3
"""Checks for overlap_compensated_row_event_dec21.md."""

from __future__ import annotations

import math
from fractions import Fraction

import numpy as np


TOLERANCE = 5.0e-12


def response(cutoff: int, z: float) -> float:
    v = z * z / (4.0 * cutoff * cutoff)
    return (1.0 - v) / (1.0 - v + z * z)


def bounded_mark(value: float) -> float:
    return 4.0 * value * value / (1.0 + 3.0 * value)


def compensated(value: np.ndarray) -> np.ndarray:
    return 3.0 * value * value / (1.0 + 3.0 * value)


def check_exact_scalar_identities() -> int:
    checks = 0
    for numerator in range(0, 101):
        value = Fraction(numerator, 100)
        mark = 4 * value * value / (1 + 3 * value)
        left = 1 - mark
        right = (1 - value) * (1 + 4 * value) / (1 + 3 * value)
        assert left == right
        assert 0 <= mark <= 1
        assert left <= Fraction(5, 4) * (1 - value)
        checks += 3
    return checks


def check_low_product_implication() -> int:
    rng = np.random.default_rng(713305)
    checks = 0
    for _ in range(100000):
        cutoff = int(rng.integers(32, 4097))
        count = int(rng.integers(1, 13))
        kappa = float(rng.uniform(0.01, 0.25))
        constant = float(rng.uniform(0.01, 0.99))
        threshold = constant * cutoff ** (-kappa)
        a = threshold ** (1.0 / count)
        rho = response(cutoff, a)
        lam = bounded_mark(rho)
        assert lam + TOLERANCE >= 1.0 - 1.25 * a * a

        # Force the product event while exercising the sharp z_1=a boundary.
        first = float(rng.uniform(0.8 * a, a * (1.0 - 1.0e-10)))
        heights = np.sort(
            np.concatenate(
                ([first], rng.uniform(first, a * (1.0 - 1.0e-12), size=count - 1))
            )
        )
        product = float(np.prod(np.minimum(1.0, heights)))
        assert product < threshold + TOLERANCE
        mark = bounded_mark(response(cutoff, float(heights[0])))
        assert mark + TOLERANCE >= lam
        checks += 4
    return checks


def check_compensated_trace() -> int:
    rng = np.random.default_rng(658712)
    checks = 0
    for _ in range(100000):
        cutoff = int(rng.integers(2, 30))
        size = int(rng.integers(1, min(128, 3 * cutoff**4) + 1))
        values = rng.uniform(0.0, 1.0, size=size)
        z = 2.0 * cutoff * np.sqrt(values)
        marks = np.array([response(cutoff, float(item)) for item in z])
        q_value = float(np.sum(compensated(marks)))
        j = 1.0 / (1.0 + 4.0 * cutoff * cutoff * values)
        trace_four = 4.0 * float(np.sum(j * j))

        # PR #658 equation (3), with a smaller finite list than the full one.
        lower = 2.0 / math.sqrt(3.0) * math.sqrt(q_value)
        upper = 4.0 / math.sqrt(3.0) * math.sqrt(q_value) + math.sqrt(3.0) / 2.0
        assert lower <= math.sqrt(trace_four) + TOLERANCE
        assert math.sqrt(trace_four) <= upper + TOLERANCE

        dimension = max(size * 4, 1)
        trace_two = 4.0 * float(np.sum(j))
        assert trace_two * trace_two <= dimension * trace_four + TOLERANCE
        checks += 3
    return checks


def check_probability_bounds() -> int:
    rng = np.random.default_rng(712713)
    checks = 0
    for _ in range(20000):
        epsilon = float(rng.uniform(0.02, 0.5))
        lam = 1.0 - epsilon / 2.0

        # A nontrivial two-state law: the bad state has mark one and
        # positive probability, while the total mean stays below 1-epsilon.
        bad_probability = float(rng.uniform(0.01, 0.8 * (1.0 - epsilon)))
        safe_cap = (1.0 - epsilon - bad_probability) / (1.0 - bad_probability)
        safe_mark = float(rng.uniform(0.0, safe_cap))
        expectation = bad_probability + (1.0 - bad_probability) * safe_mark
        assert expectation <= 1.0 - epsilon + TOLERANCE
        assert bad_probability > 0.0
        assert bad_probability <= expectation / lam + TOLERANCE
        good_probability = 1.0 - bad_probability
        assert good_probability + TOLERANCE >= 1.0 - expectation / lam
        assert 1.0 - (1.0 - epsilon) / lam >= epsilon / 2.0
        checks += 4
    return checks


def check_conditional_pythagoras() -> int:
    rng = np.random.default_rng(711713)
    checks = 0
    for _ in range(20000):
        # Uniform atoms make the nested conditional expectations exact sums.
        f_groups = int(rng.integers(2, 7))
        g_per_f = int(rng.integers(2, 6))
        atoms_per_g = int(rng.integers(2, 7))
        shape = (f_groups, g_per_f, atoms_per_g)
        marks = rng.uniform(0.0, 1.0, size=shape)
        mean_g = np.mean(marks, axis=2, keepdims=True)
        mean_f = np.mean(marks, axis=(1, 2), keepdims=True)
        epsilon = 0.08
        event_f = (mean_f[:, 0, 0] <= 1.0 - 2.0 * epsilon)
        event = event_f[:, None, None]

        total = float(np.mean(np.where(event, (marks - mean_f) ** 2, 0.0)))
        within = float(np.mean(np.where(event, (marks - mean_g) ** 2, 0.0)))
        discarded = float(np.mean(np.where(event, (mean_g - mean_f) ** 2, 0.0)))
        assert abs(total - within - discarded) <= 2.0e-14

        lam = 1.0 - epsilon
        bad = marks >= lam
        bad_event_probability = float(np.mean(np.logical_and(bad, event)))
        assert bad_event_probability <= total / (epsilon * epsilon) + TOLERANCE
        assert discarded >= -TOLERANCE
        checks += 3
    return checks


def check_free_and_resonant_fixtures() -> int:
    checks = 0
    previous = 0.0
    for cutoff in (8, 12, 16, 32, 64, 128):
        # Identity field: lowest thermal momentum is pi/N and R=1 exactly.
        v = math.sin(math.pi / (2.0 * cutoff)) ** 2
        z = 2.0 * cutoff * math.sqrt(v)
        mark = bounded_mark(response(cutoff, z))
        assert 0.0 < mark < 0.027
        assert mark > previous
        previous = mark
        checks += 2

    # Exact charged thermal resonance with zero spatial toron.
    assert response(32, 0.0) == 1.0
    assert bounded_mark(response(32, 0.0)) == 1.0
    checks += 2
    return checks


def main() -> None:
    exact = check_exact_scalar_identities()
    product = check_low_product_implication()
    trace = check_compensated_trace()
    probability = check_probability_bounds()
    conditional = check_conditional_pythagoras()
    fixtures = check_free_and_resonant_fixtures()
    total = exact + product + trace + probability + conditional + fixtures
    print(f"PASS {total}")
    print(f"exact scalar identities={exact}")
    print(f"low-product implications={product}")
    print(f"compensated trace inequalities={trace}")
    print(f"probability inequalities={probability}")
    print(f"conditional variance identities={conditional}")
    print(f"free/resonant fixtures={fixtures}")


if __name__ == "__main__":
    main()
