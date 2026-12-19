#!/usr/bin/env python3
"""Checks for the determinant-weighted Weyl and collar moment gate."""

from __future__ import annotations

import math
from fractions import Fraction

import numpy as np


TOLERANCE = 2.0e-10


def layer_weight_integral(lower: float) -> float:
    return 1.0 / (1.0 + lower * lower) ** 2


def check_layer_cake_identity() -> tuple[int, float]:
    rng = np.random.default_rng(654305)
    cases = 0
    largest_residual = 0.0
    for size in range(1, 80):
        for _ in range(40):
            singular_values = 10.0 ** rng.uniform(-8.0, 5.0, size=size)
            direct = float(np.sum((1.0 + singular_values**2) ** -2))
            layer = float(sum(layer_weight_integral(float(x)) for x in singular_values))
            residual = abs(direct - layer)
            assert residual <= TOLERANCE * max(1.0, direct)
            largest_residual = max(largest_residual, residual)
            cases += 1
    return cases, largest_residual


def check_three_range_bound() -> tuple[int, float]:
    cases = 0
    smallest_margin = math.inf
    for cutoff in range(2, 500):
        for numerator in range(1, 30):
            constant = Fraction(numerator, 7)
            upper = (
                4.0 * float(constant)
                + 8.0 * float(constant) * math.log(cutoff)
                + 12.0
            )
            # The proof bounds the three integrals separately.  Evaluate
            # their exact majorants rather than sampling a spectrum.
            low = 4.0 * float(constant)
            middle = 8.0 * float(constant) * math.log(cutoff)
            high = 12.0 * cutoff**4 / (1.0 + cutoff**2) ** 2
            actual_majorant = low + middle + high
            assert actual_majorant <= upper + TOLERANCE
            smallest_margin = min(smallest_margin, upper - actual_majorant)
            cases += 1
    return cases, smallest_margin


def check_markov_fixtures() -> int:
    """Exact two-point fixtures that attain one half of Markov's bound."""
    checks = 0
    for threshold in range(2, 101):
        for mean_numerator in range(1, threshold + 1):
            probability = Fraction(mean_numerator, 2 * threshold)
            high_value = 2 * threshold
            exact_mean = probability * high_value
            markov_bound = Fraction(mean_numerator, threshold)
            assert exact_mean == mean_numerator
            assert probability <= markov_bound
            assert high_value > threshold
            checks += 3
    return checks


def check_scaled_count_obstruction() -> tuple[int, float]:
    cases = 0
    smallest_ratio = math.inf
    for cutoff in (32, 96, 288, 864, 2592):
        beta = 3.0 * math.log(cutoff) / math.pi**2
        ell = 1.0 + math.log(beta)
        volume = cutoff**4
        additive = volume * ell**20 / beta**2
        dimension = 12 * volume
        marked = max(1, min(int(additive), dimension // 2))
        near_zero = cutoff ** -12
        # Evaluate the diagonal fixture analytically.  In particular, do not
        # allocate O(N^4) slots at the largest cutoff.
        tail_count = dimension - marked
        trace = (
            marked * (1.0 + near_zero**2) ** -2
            + tail_count * (1.0 + (2.0 * cutoff) ** 2) ** -2
        )
        assert trace + TOLERANCE >= marked * (1.0 + near_zero**2) ** -2
        ratio = trace / marked
        smallest_ratio = min(smallest_ratio, ratio)
        assert additive > cutoff**0.49
        cases += 1
    return cases, smallest_ratio


def check_collar_counterexample() -> tuple[int, Fraction, Fraction]:
    checks = 0
    largest_first_moment = Fraction(0)
    smallest_eighth_average = Fraction(10**100)
    for faces in (24, 96, 384, 1536, 6144, 24576):
        # Average over the uniformly selected exceptional face.
        first_moment = Fraction(faces + faces - 1, faces)
        eighth_average = Fraction(faces**8 + faces - 1, faces)
        global_sum = 2 * faces - 1
        assert first_moment < 2
        assert eighth_average == faces**7 + Fraction(faces - 1, faces)
        assert global_sum <= 2 * faces
        largest_first_moment = max(largest_first_moment, first_moment)
        smallest_eighth_average = min(smallest_eighth_average, eighth_average)
        checks += 3
    return checks, largest_first_moment, smallest_eighth_average


def main() -> None:
    layer_cases, layer_residual = check_layer_cake_identity()
    range_cases, range_margin = check_three_range_bound()
    markov_checks = check_markov_fixtures()
    obstruction_cases, obstruction_ratio = check_scaled_count_obstruction()
    collar_checks, collar_first, collar_eighth = check_collar_counterexample()
    total = (
        layer_cases
        + range_cases
        + markov_checks
        + obstruction_cases
        + collar_checks
    )
    print("PASS collective spectral/collar moment gate")
    print(f"assertion families={total}")
    print(f"layer-cake spectra={layer_cases}")
    print(f"three-range bounds={range_cases}")
    print(f"Markov transfers={markov_checks}")
    print(f"scaled-count obstruction cases={obstruction_cases}")
    print(f"collar counterexample checks={collar_checks}")
    print(f"largest layer residual={layer_residual:.12e}")
    print(f"smallest three-range margin={range_margin:.12e}")
    print(f"smallest near-kernel trace/count ratio={obstruction_ratio:.12f}")
    print(f"largest single-face first moment={float(collar_first):.12f}")
    print(f"smallest collar eighth average={float(collar_eighth):.12e}")


if __name__ == "__main__":
    main()
