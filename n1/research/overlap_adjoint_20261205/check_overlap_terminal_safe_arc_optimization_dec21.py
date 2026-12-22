#!/usr/bin/env python3
"""Exact and finite-grid checks for the optimized terminal safe arc."""

from fractions import Fraction
from math import cos, pi, sin, sqrt


def require(condition: bool, label: str) -> None:
    if not condition:
        raise AssertionError(label)


# Reference mass and exact rational comparisons.
require(Fraction(1, 3) / 125 == Fraction(1, 375), "reference mass")
require(Fraction(1, 124) - Fraction(1, 684) == Fraction(35, 5301),
        "existing-threshold gap")
require(Fraction(35, 5301) > Fraction(1, 152), "152 margin")
require(152 * 152 == 23104, "displacement coefficient")
require(248 * 248 == 61504, "strong-threshold coefficient")
require(Fraction(1, 375) - Fraction(1, 750) == Fraction(1, 750),
        "probability split")
require(Fraction(1, 750) / Fraction(1, 4000) == Fraction(16, 3),
        "total-error improvement")
require(Fraction(47524, 23104) > Fraction(205, 100),
        "coefficient improvement")
require((Fraction(1, 750) / 23104) / (Fraction(1, 4000) / 47524)
        > Fraction(1096, 100), "pure-displacement improvement")

# Rational proof of ||Y_b||<123 after sin x>(999/1000)x.
pi_lower = Fraction(333, 106)
asymptotic_upper = Fraction(384000, 999) / pi_lower
require(asymptotic_upper < 123, "all-mode rational upper bound")
require(40704000 < 123 * 332667, "cross-multiplied upper bound")
require(Fraction(1, 1 + 123 * 123) > Fraction(1, 124 * 124),
        "flat singular-value gap")

# Direct quadrature of the cos^2 base mass.
steps = 300000
width = pi / steps
whole = 0.0
safe = 0.0
for j in range(steps):
    theta = (j + 0.5) * width
    value = cos(theta / 2.0) ** 2
    whole += value
    if pi / 3.0 <= theta <= 2.0 * pi / 3.0:
        safe += value
require(abs(safe / whole - 1.0 / 3.0) < 2.0e-10, "base quadrature")

# Direct finite-b check of the exact all-mode envelope, including large b.
for b in list(range(3, 10000)) + [10**4, 10**5, 10**6, 10**7]:
    x = pi / (96.0 * b)
    envelope = (2.0 / (b + 1.0)) * (2.0 / sin(x) + 1.0)
    require(envelope < 123.0, f"exact envelope at b={b}")
    require(1.0 / sqrt(1.0 + envelope * envelope) > 1.0 / 124.0,
            f"exact gap at b={b}")

# The leading deterministic allowance has its unique maximum at eta=pi/3.
def leading_allowance(eta: float) -> float:
    return eta * eta * (1.0 - 2.0 * eta / pi)


optimum = leading_allowance(pi / 3.0)
for j in range(1, 100000):
    eta = (pi / 2.0) * j / 100000.0
    require(leading_allowance(eta) <= optimum + 1.0e-15,
            "safe-arc deterministic optimum")

print("PASS 120014")
