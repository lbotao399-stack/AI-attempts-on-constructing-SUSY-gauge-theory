#!/usr/bin/env python3
"""Exact and finite checks for overlap_six_sevenths_barrier_dec22.md."""

from fractions import Fraction
from math import isclose, log
from random import Random


def objective(u: float, tau: float, depth: float) -> float:
    return max(1.0 / (tau * depth), tau**3, depth * u**4)


def main() -> None:
    # Exact exponent cancellation in the weighted geometric mean.
    weights = (Fraction(3, 7), Fraction(1, 7), Fraction(3, 7))
    tau_exponent = -weights[0] + 3 * weights[1]
    depth_exponent = -weights[0] + weights[2]
    u_exponent = 4 * weights[2]
    assert sum(weights) == 1
    assert tau_exponent == 0
    assert depth_exponent == 0
    assert u_exponent == Fraction(12, 7)

    # The equalizer is exact for many scales.
    for u in (0.8, 0.3, 0.1, 0.03, 0.001):
        tau = u ** (4.0 / 7.0)
        depth = u ** (-16.0 / 7.0)
        target = u ** (12.0 / 7.0)
        terms = (1.0 / (tau * depth), tau**3, depth * u**4)
        assert all(isclose(term, target, rel_tol=2e-14) for term in terms)

    # Random scale tests of the sharp lower bound.
    rng = Random(20261222)
    checks = 0
    for _ in range(200000):
        u = 10.0 ** rng.uniform(-8.0, -0.001)
        tau = 10.0 ** rng.uniform(-10.0, 2.0)
        depth = 10.0 ** rng.uniform(-2.0, 16.0)
        assert objective(u, tau, depth) >= u ** (12.0 / 7.0) * (1 - 2e-14)
        checks += 1

    # General low-floor version of (5): z^(3/7).
    for z in (0.7, 0.2, 1e-3, 1e-12):
        tau = z ** (1.0 / 7.0)
        depth = z ** (-4.0 / 7.0)
        target = z ** (3.0 / 7.0)
        terms = (1.0 / (tau * depth), tau**3, depth * z)
        assert all(isclose(term, target, rel_tol=2e-14) for term in terms)

    # Equation (7): (u0^4 beta^(-3/50))^(3/7).
    # u0^4=(log(beta)/beta)^2, hence beta exponent is
    # -6/7-9/350=-309/350 and log(beta) exponent is 6/7.
    beta_exponent = -Fraction(6, 7) - Fraction(9, 350)
    assert beta_exponent == -Fraction(309, 350)
    beta = 10.0**12
    left = (((log(beta) / beta) ** 2) * beta ** (-3.0 / 50.0)) ** (3.0 / 7.0)
    right = log(beta) ** (6.0 / 7.0) * beta ** (-309.0 / 350.0)
    assert isclose(left, right, rel_tol=3e-14)

    # Abstract saturation lists: only their cardinalities matter.
    area = 10**6
    tau = 0.1
    depth = 10**4
    h = tau * depth
    join_slots = int(area / h)
    band_slots = int(area * depth * tau**4 / h)
    u0 = 0.02
    low_slots = int(area * depth * u0**4)
    assert join_slots == int(area / (tau * depth))
    assert band_slots == int(area * tau**3)
    assert low_slots == 1600

    print(f"PASS {checks + 28} checks")


if __name__ == "__main__":
    main()
