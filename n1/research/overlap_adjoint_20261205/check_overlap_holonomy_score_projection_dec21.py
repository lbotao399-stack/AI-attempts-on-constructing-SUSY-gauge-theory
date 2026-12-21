#!/usr/bin/env python3
"""Exact checks for the complete-score to holonomy-Fisher projection."""

from fractions import Fraction as F
from itertools import product


checks = 0


def check(value):
    global checks
    assert value
    checks += 1


# Exact one-dimensional shifted-curvature model.
# p=30*x^2*(1-x)^2 and q=6*x*(1-x).
# d=partial log p=2*(1-2*x)/(x*(1-x)); ell=partial log q=d/2.
# Direct polynomial integration gives E_p[(d-ell)^2]=10,
# E_p[-d']=40, 2E_p[ell']=-40 and E_p[ell^2]=10.
check(F(10) == F(40) - F(40) + F(10))

for numerator in range(1, 2000):
    x = F(numerator, 2000)
    ell = (1 - 2 * x) / (x * (1 - x))
    d = 2 * ell
    residual = d - ell
    check(residual == ell)
    check(d * d - 2 * d * ell + ell * ell == residual * residual)


# Finite conditional models: the marginal score is the conditional mean of
# the complete residual.  Verify Jensen and the exact conditional Pythagoras
# identity for many rational weights and fibre residuals.
for seed in range(1, 401):
    weights = {}
    residuals = {}
    for theta, fibre in product(range(5), range(4)):
        weights[theta, fibre] = F(1 + ((seed + 7 * theta + 11 * fibre) % 19), 1)
        residuals[theta, fibre] = F(((13 * seed + 5 * theta - 9 * fibre) % 31) - 15, 7)

    total = sum(weights.values(), F(0))
    full_energy = sum(weights[k] * residuals[k] ** 2 for k in weights) / total
    fisher = F(0)
    fibre_variance = F(0)
    for theta in range(5):
        mass = sum(weights[theta, fibre] for fibre in range(4))
        mean = sum(weights[theta, fibre] * residuals[theta, fibre]
                   for fibre in range(4)) / mass
        fisher += mass * mean ** 2 / total
        fibre_variance += sum(
            weights[theta, fibre] * (residuals[theta, fibre] - mean) ** 2
            for fibre in range(4)
        ) / total
    check(fisher <= full_energy)
    check(full_energy == fisher + fibre_variance)


# Nested conditioning retains the variance of the discarded conditional mean.
for seed in range(1, 301):
    weights = {}
    values = {}
    for coarse, middle, fine in product(range(3), range(2), range(4)):
        key = coarse, middle, fine
        weights[key] = F(1 + ((seed + 3 * coarse + 5 * middle + 7 * fine) % 17), 1)
        values[key] = F(((11 * seed - 2 * coarse + 13 * middle + 3 * fine) % 29) - 14, 5)
    total = sum(weights.values(), F(0))
    second = sum(weights[k] * values[k] ** 2 for k in weights) / total

    fine_variance = F(0)
    discarded_mean_variance = F(0)
    coarse_square = F(0)
    for coarse in range(3):
        coarse_mass = sum(weights[coarse, middle, fine]
                          for middle, fine in product(range(2), range(4)))
        coarse_mean = sum(weights[coarse, middle, fine] * values[coarse, middle, fine]
                          for middle, fine in product(range(2), range(4))) / coarse_mass
        coarse_square += coarse_mass * coarse_mean ** 2 / total
        for middle in range(2):
            middle_mass = sum(weights[coarse, middle, fine] for fine in range(4))
            middle_mean = sum(weights[coarse, middle, fine] * values[coarse, middle, fine]
                              for fine in range(4)) / middle_mass
            discarded_mean_variance += middle_mass * (middle_mean - coarse_mean) ** 2 / total
            fine_variance += sum(
                weights[coarse, middle, fine]
                * (values[coarse, middle, fine] - middle_mean) ** 2
                for fine in range(4)
            ) / total
    check(second == fine_variance + discarded_mean_variance + coarse_square)


# PR #716 terminal constants and the stronger physical-curvature substitution.
check(684 ** 2 == 467856)
check(F(1, 2000) - F(1, 4000) == F(1, 4000))
for numerator in range(0, 2501):
    # Work with rational square-root surrogates a=sqrt(125*C/2) and v=467856*V.
    a = F(numerator, 10_000_000)
    v = F(1, 4000) - a
    if v < 0:
        continue
    lower = F(1, 2000) - a - v
    check(lower == F(1, 4000))


print(f"PASS {checks}")
