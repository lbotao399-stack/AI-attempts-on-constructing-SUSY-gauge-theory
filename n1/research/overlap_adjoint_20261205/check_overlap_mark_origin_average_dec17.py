#!/usr/bin/env python3
"""Finite symmetry checks for overlap_mark_origin_average_dec17.md."""

from fractions import Fraction
import itertools

import numpy as np


def check_discrete_top_law_identity() -> None:
    # A translation orbit of fields. A fixed-origin source is invariant under
    # block translations, hence its orbit data have period c.
    extent = 12
    block = 3
    p_base = tuple(Fraction(value, 17) for value in (3, 8, 5))
    m_base = tuple(Fraction(value, 13) for value in (2, 7, 4))
    p0 = tuple(p_base[index % block] for index in range(extent))
    m0 = tuple(m_base[index % block] for index in range(extent))

    translated_p = []
    translated_m = []
    means = []
    for origin in range(block):
        p = tuple(p0[(index - origin) % extent] for index in range(extent))
        m = tuple(m0[(index - origin) % extent] for index in range(extent))
        translated_p.append(p)
        translated_m.append(m)
        normalization = sum(p)
        means.append(sum(x * y for x, y in zip(p, m)) / normalization)
    assert all(value == means[0] for value in means)

    p_bar = tuple(
        sum(translated_p[origin][index] for origin in range(block)) / block
        for index in range(extent)
    )
    numerator = tuple(
        sum(
            translated_p[origin][index] * translated_m[origin][index]
            for origin in range(block)
        )
        / block
        for index in range(extent)
    )
    m_bar = tuple(x / y for x, y in zip(numerator, p_bar))
    mixture_mean = sum(x * y for x, y in zip(p_bar, m_bar)) / sum(p_bar)
    assert mixture_mean == means[0]
    assert all(value == p_bar[0] for value in p_bar)
    assert all(value == m_bar[0] for value in m_bar)


def check_weight_derivative_cancellation() -> None:
    rng = np.random.default_rng(2026121701)
    origins = 81
    p_value = 0.73
    m_value = 0.19
    dp = rng.normal(size=origins)
    dm = rng.normal(size=origins)

    # Derivative of (sum p_s m_s)/(sum p_s) at an origin-independent flat
    # value. All dp_s terms cancel exactly, leaving the mean dm_s.
    numerator_prime = np.sum(dp * m_value + p_value * dm)
    denominator = origins * p_value
    denominator_prime = np.sum(dp)
    quotient_prime = (
        numerator_prime * denominator
        - origins * p_value * m_value * denominator_prime
    ) / denominator**2
    assert abs(quotient_prime - np.mean(dm)) < 3.0e-15


def check_four_dimensional_origin_average() -> None:
    extent = 12
    block = 3
    rng = np.random.default_rng(2026121702)
    cell = rng.normal(size=(block,) * 4)
    base = np.tile(cell, (extent // block,) * 4)

    averaged = np.zeros_like(base)
    for shift in itertools.product(range(block), repeat=4):
        shifted = base
        for axis, amount in enumerate(shift):
            shifted = np.roll(shifted, amount, axis=axis)
        averaged += shifted
    averaged /= block**4

    transform = np.fft.fftn(averaged)
    assert abs(transform[(0, 0, 0, 0)]) > 1.0
    transform[(0, 0, 0, 0)] = 0.0
    assert np.max(np.abs(transform)) < 3.0e-10

    # The comparator extracts the remaining constant toron coefficient.
    toron_subtracted = averaged - np.mean(averaged)
    assert np.max(np.abs(toron_subtracted)) < 3.0e-15


def check_bounded_mixture() -> None:
    rng = np.random.default_rng(2026121703)
    weights = rng.random(81)
    marks = 20.0 * rng.random(81)
    mixed = np.dot(weights, marks) / np.sum(weights)
    assert 0.0 <= mixed <= 20.0


def main() -> None:
    check_discrete_top_law_identity()
    check_weight_derivative_cancellation()
    check_four_dimensional_origin_average()
    check_bounded_mixture()
    print(
        "origin-averaged mark checks: PASS; exact translated means, "
        "weighted mixture, quotient derivative, 4D Fourier cancellation, "
        "toron subtraction, and boundedness verified"
    )


if __name__ == "__main__":
    main()
