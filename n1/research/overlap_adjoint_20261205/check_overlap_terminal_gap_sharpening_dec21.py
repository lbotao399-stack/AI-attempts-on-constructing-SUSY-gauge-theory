#!/usr/bin/env python3
"""Exact and deterministic checks for the sharpened terminal gap."""

from fractions import Fraction as F
from math import pi, sin, sqrt


checks = 0


def check(statement):
    global checks
    assert statement
    checks += 1


# Rational analytic constants.
check(F(10, 6 * 96**2) < F(1, 1000))
check(F(333, 106) < F.from_float(pi))
check(F(54272000, 332667) + F(1, 2) < 164)
check(1 + 164**2 < 165**2)
check(F(1, 165) - F(1, 684) == F(173, 37620))
check(F(173, 37620) > F(1, 218))
check(218**2 == 47524)
check(684**2 == 467856)
check(F(467856, 47524) > F(984, 100))


# Direct uniform replay of (5) on a large range of admitted b. The analytic
# proof uses sin x >= 999 x/1000; the direct values are strictly stronger.
eta = pi / 4
for b in range(3, 20000):
    n = 32 * b
    inverse_bound = 2 / sin(eta / n)
    y_bound = 2 / (b + 1) * (inverse_bound + 1)
    check(y_bound < 164)
    flat_gap = 1 / sqrt(1 + y_bound**2)
    check(flat_gap > F(1, 165))
    check(flat_gap - F(1, 684) > F(1, 218))


# Exact event-budget algebra for rational physical suppliers.
for numerator in range(0, 2501):
    fisher_amplitude = F(numerator, 10_000_000)
    displacement_cost = F(1, 4000) - fisher_amplitude
    if displacement_cost < 0:
        continue
    lower = F(1, 2000) - fisher_amplitude - displacement_cost
    check(lower == F(1, 4000))


print(f"PASS {checks}")
