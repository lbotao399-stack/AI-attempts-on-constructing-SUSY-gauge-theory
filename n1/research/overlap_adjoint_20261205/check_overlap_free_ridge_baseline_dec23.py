#!/usr/bin/env python3
"""Exact diagnostics for the fixed-resolution free ridge baseline."""

from fractions import Fraction

checks = 0
terminal_dimension = 12 * 32**4
gap_lower_bound = Fraction(1, 4097)
ridge_strength = Fraction(1, 4097 * 16384)
free_loss_bound = Fraction(3, 64)

b = 1
for _ in range(200):
    b *= 3
    fine_side = 32 * b
    rho = Fraction(2, b + 1)
    assert rho * (fine_side + 1) < 64
    assert Fraction(1, 1 + (rho * (fine_side + 1)) ** 2) > gap_lower_bound
    checks += 2

assert terminal_dimension == 12 * 2**20
assert ridge_strength / gap_lower_bound == Fraction(1, 16384)
assert terminal_dimension * (ridge_strength / gap_lower_bound) ** 2 == free_loss_bound
checks += 3

for denominator in range(1, 401):
    for numerator in range(1, denominator + 1):
        g = gap_lower_bound + (1 - gap_lower_bound) * Fraction(numerator, denominator)
        loss = ridge_strength**2 / (g + ridge_strength) ** 2
        assert loss <= (ridge_strength / gap_lower_bound) ** 2
        assert terminal_dimension * loss <= free_loss_bound
        checks += 2

for size in [4, 8, 12, 16, 32, 64]:
    for denominator in range(2, 202):
        spectrum = [
            gap_lower_bound
            + (1 - gap_lower_bound)
            * Fraction((7 * i + 3) % denominator, denominator)
            for i in range(size)
        ]
        loss = sum(ridge_strength**2 / (g + ridge_strength) ** 2 for g in spectrum)
        assert loss <= Fraction(size, terminal_dimension) * free_loss_bound
        checks += 1

stability_upper = (
    Fraction(16384, 1) / ridge_strength
    + Fraction(3 * terminal_dimension, 1) / ridge_strength**2
)
epsilon_threshold = Fraction(61, 64) / stability_upper
assert 4096**2 > terminal_dimension
assert free_loss_bound + stability_upper * epsilon_threshold == 1
for numerator in range(1, 1000):
    epsilon = epsilon_threshold * Fraction(numerator, 1000)
    assert free_loss_bound + stability_upper * epsilon < 1
    checks += 1

zero_loss = ridge_strength**2 / ridge_strength**2
assert zero_loss == 1
assert 4 * zero_loss == 4
checks += 2

print(f"PASS {checks} exact free-ridge checks")
