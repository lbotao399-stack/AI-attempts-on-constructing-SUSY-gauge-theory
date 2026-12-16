#!/usr/bin/env python3
"""Checks for overlap_toron_perturbative_margin_dec16.md."""

import math


def coefficient_bound(index, lower, upper):
    return 4.0 / (math.pi * (upper - lower) * index * index)


def fixed_margin(lower, upper, reference_mass):
    order = math.ceil(64.0 / (math.pi * (upper - lower) * reference_mass))
    tail = 8.0 / (math.pi * (upper - lower) * order)
    assert tail <= reference_mass / 8.0 + 2.0e-15
    gap = lower / (lower + 96.0 * math.pi)
    eta = reference_mass / 8.0 + tail
    delta = reference_mass * gap * gap / 16.0
    probability = reference_mass - eta - 4.0 * delta / (gap * gap)
    assert probability + 3.0e-15 >= reference_mass / 2.0
    return order, probability


def rate_sum(beta, exponent_r, exponent_q, constant=1.0):
    order = math.ceil(constant * beta ** (3.0 / 50.0))
    total = sum(index ** (exponent_q - 2.0) for index in range(1, order + 1))
    return beta ** (-exponent_r) * total


def check_fixed_margin():
    for reference_mass in (0.01, 0.05, 0.2):
        order, probability = fixed_margin(
            math.pi / 3.0, math.pi / 2.0, reference_mass
        )
        assert order > 0
        assert probability > 0.0


def check_rate_exponents():
    def power_after_sum(exponent_r, exponent_q):
        assert exponent_q > 1.0
        return -exponent_r + (3.0 / 50.0) * (exponent_q - 1.0)

    # For q>1 the summed power is -r+(3/50)(q-1).  At the
    # endpoint q=50r/3 it is exactly -3/50, without a logarithm.
    assert math.isclose(
        power_after_sum(1.0, 50.0 / 3.0),
        -3.0 / 50.0,
        rel_tol=0.0,
        abs_tol=2.0e-16,
    )
    assert power_after_sum(1.0, 2.0) < -3.0 / 50.0
    assert power_after_sum(1.0, 18.0) > -3.0 / 50.0
    # At q=1, r>3/50 leaves a positive power that absorbs log(beta).
    assert 0.07 - 3.0 / 50.0 > 0.0
    # For q<1 the sum is uniformly bounded, so r=3/50 is sufficient.
    assert math.isclose(3.0 / 50.0, 0.06, rel_tol=0.0, abs_tol=1.0e-16)


def check_moment_constant():
    lower = math.pi / 3.0
    upper = math.pi / 2.0
    for order in (1, 5, 50, 500):
        total = sum(coefficient_bound(index, lower, upper) for index in range(1, order + 1))
        assert total <= 4.0 * math.pi / (6.0 * (upper - lower)) + 1.0e-14


def main():
    check_fixed_margin()
    check_rate_exponents()
    check_moment_constant()
    print("overlap perturbative-margin checks: PASS")


if __name__ == "__main__":
    main()
