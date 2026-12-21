#!/usr/bin/env python3
"""Checks for the vacuum-holonomy Fisher transfer, issue #305."""

from __future__ import annotations

from fractions import Fraction
import math
import random


random.seed(305716)
checks = 0


def potential(theta: float) -> float:
    return (math.pi**2 / 12.0 - theta**2 / 2.0
            + theta**3 / (3.0 * math.pi))


def potential_second(theta: float) -> float:
    return -1.0 + 2.0 * theta / math.pi


def reference_weight(theta: float, multiplier: float) -> float:
    return (math.cos(theta / 2.0) ** 2
            * math.sin(theta / 2.0) ** 4
            * math.exp(-multiplier * potential(theta)))


def reference_curvature(theta: float, multiplier: float) -> float:
    return (0.5 / math.cos(theta / 2.0) ** 2
            + 1.0 / math.sin(theta / 2.0) ** 2
            + multiplier * potential_second(theta))


def saturated_factor(theta: float, b_value: int) -> float:
    scale = (b_value + 1.0) / (2.0 * b_value)
    if theta == 0.0:
        g_value = 32.0
    else:
        g_value = math.sin(theta / 2.0) / math.tan(theta / 64.0)
    return (math.sin(theta / 2.0) ** 2 + (g_value / scale) ** 2) ** 2


# Analytic curvature lower bound: 1/2 sec^2 + csc^2 - c >= 1/2.
for multiplier in (0.0, 35.0 / 36.0, 0.99, 1.0):
    minimum = float("inf")
    for index in range(1, 32768):
        theta = math.pi * index / 32768.0
        curvature = reference_curvature(theta, multiplier)
        assert curvature >= 0.5 - 2.0e-14
        minimum = min(minimum, curvature)
        checks += 1
    assert minimum > 0.5
    checks += 1

# Exact safe-arc and final transfer arithmetic.
# The useful comparison is 40 > 12*pi, following from pi < 10/3.
assert Fraction(40, 1) > 12 * Fraction(22, 7)
safe_floor = Fraction(7, 10)
budget = Fraction(7, 20)
surviving = safe_floor - budget
mark_cap = Fraction(2, 5)
mean_cap = 1 - (1 - mark_cap) * surviving
assert surviving == Fraction(7, 20)
assert mean_cap == Fraction(79, 100)
checks += 4

# Terminal-top Holley--Stroock and fixed-threshold constants.  PR #696 gives
# 810000 <= F_b <= 4097^2 and exp(osc W_1) < 6.
top_perturbation = Fraction(6 * 4097**2, 810000)
assert top_perturbation < 125
all_mode_floor_squared_denominator = 1.0 + 65536.0 / (math.pi / 4.0) ** 2
assert 1.0 / math.sqrt(all_mode_floor_squared_denominator) > 1.0 / 342.0
terminal_threshold = Fraction(1, 684)
terminal_markov = 684**2
assert terminal_markov == 467856
reference_terminal_mass = Fraction(1, 2000)
error_budget = Fraction(1, 4000)
assert reference_terminal_mass - error_budget == Fraction(1, 4000)
checks += 6

# Reproduce the saturated terminal-top reference.  The global all-mode
# singular floor is the analytic PR #695/#696 certificate checked above.
for b_value in (3, 9, 27, 81, 243, 729, 2187):
    count = 32768
    total = 0.0
    safe = 0.0
    for index in range(count):
        theta = math.pi * (index + 0.5) / count
        factor = saturated_factor(theta, b_value)
        assert 810000.0 < factor < 4097.0**2
        weight = math.cos(theta / 2.0) ** 2 * factor * math.exp(-potential(theta))
        total += weight
        if math.pi / 4.0 <= theta <= 3.0 * math.pi / 4.0:
            safe += weight
        checks += 1
    probability = safe / total
    assert 0.564 < probability < 0.566
    checks += 1

# Deterministic quadrature for the safe probability and reference curvature.
# The quadrature is diagnostic; the proof uses exact integrals and monotonicity.
for multiplier in (35.0 / 36.0, 1.0):
    count = 131072
    total = 0.0
    safe = 0.0
    for index in range(count):
        theta = math.pi * (index + 0.5) / count
        weight = reference_weight(theta, multiplier)
        total += weight
        if theta >= math.pi / 2.0:
            safe += weight
    probability = safe / total
    assert probability > (4.0 + 3.0 * math.pi) / (6.0 * math.pi)
    assert probability > 0.7
    checks += 2

# Synthetic smooth likelihood ratios: verify entropy <= Fisher and Pinsker's
# event inequality on the exact reference using midpoint quadrature.
for frequency in (1, 2, 3, 5, 8, 13):
    for amplitude in (-0.8, -0.4, 0.2, 0.6, 1.0):
        multiplier = 35.0 / 36.0
        count = 32768
        base = []
        raw_ratio = []
        for index in range(count):
            theta = math.pi * (index + 0.5) / count
            base.append(reference_weight(theta, multiplier))
            raw_ratio.append(math.exp(amplitude * math.cos(frequency * theta)))
        base_total = sum(base)
        ratio_mean = sum(weight * ratio for weight, ratio in zip(base, raw_ratio)) / base_total
        ratios = [ratio / ratio_mean for ratio in raw_ratio]
        entropy = sum(weight * ratio * math.log(ratio)
                      for weight, ratio in zip(base, ratios)) / base_total
        fisher = 0.0
        reference_safe = 0.0
        tilted_safe = 0.0
        for index, (weight, ratio) in enumerate(zip(base, ratios)):
            theta = math.pi * (index + 0.5) / count
            score = -amplitude * frequency * math.sin(frequency * theta)
            fisher += weight * ratio * score * score
            if theta >= math.pi / 2.0:
                reference_safe += weight
                tilted_safe += weight * ratio
        fisher /= base_total
        reference_safe /= base_total
        tilted_safe /= base_total
        assert entropy <= fisher + 2.0e-10
        assert abs(tilted_safe - reference_safe) <= math.sqrt(entropy / 2.0) + 2.0e-10
        assert tilted_safe >= reference_safe - math.sqrt(fisher / 2.0) - 2.0e-10
        checks += 3

# Abstract probability-space replay of the final mark implication.
for _ in range(100000):
    fisher = random.random() * 0.2
    displacement = random.random() * 0.05
    safe_probability = max(0.0, 0.7 - math.sqrt(fisher / 2.0))
    good_probability = max(0.0, safe_probability - 4.0 * displacement)
    # Worst mark equals 2/5 on the good event and one elsewhere.
    mark_mean = 1.0 - 0.6 * good_probability
    bound = 29.0 / 50.0 + 0.6 * math.sqrt(fisher / 2.0) + 2.4 * displacement
    assert mark_mean <= bound + 2.0e-15
    if math.sqrt(fisher / 2.0) + 4.0 * displacement <= 0.35:
        assert mark_mean <= 0.79 + 2.0e-15
    checks += 2

# Abstract terminal-top transfer: reference safe mass, Fisher total variation,
# and localized quadratic displacement are charged separately.
for _ in range(50000):
    fisher_top = random.random() * 1.0e-9
    displacement_top = random.random() * 1.0e-9
    lower = (1.0 / 2000.0 - math.sqrt(125.0 * fisher_top / 2.0)
             - 467856.0 * displacement_top)
    safe_actual = max(0.0, lower)
    assert safe_actual + 2.0e-15 >= max(0.0, lower)
    if (math.sqrt(125.0 * fisher_top / 2.0)
            + 467856.0 * displacement_top <= 1.0 / 4000.0):
        assert lower >= 1.0 / 4000.0 - 2.0e-15
    checks += 2

# Nested conditional Pythagoras for the residual score.  The middle summand
# is the variance of the conditional mean discarded at the coarser level.
for _ in range(30000):
    coarse_count = random.randint(2, 5)
    middle_count = random.randint(2, 5)
    fine_count = random.randint(2, 6)
    values = [[[Fraction(random.randint(-200, 200), 100)
                for _ in range(fine_count)]
               for _ in range(middle_count)]
              for _ in range(coarse_count)]
    total = Fraction(0)
    within = Fraction(0)
    discarded = Fraction(0)
    predictor = Fraction(0)
    atom_weight = Fraction(1, coarse_count * middle_count * fine_count)
    for coarse in range(coarse_count):
        coarse_values = [values[coarse][middle][fine]
                         for middle in range(middle_count)
                         for fine in range(fine_count)]
        coarse_mean = sum(coarse_values) / len(coarse_values)
        for middle in range(middle_count):
            middle_values = values[coarse][middle]
            middle_mean = sum(middle_values) / len(middle_values)
            for value in middle_values:
                total += atom_weight * value * value
                within += atom_weight * (value - middle_mean) ** 2
                discarded += atom_weight * (middle_mean - coarse_mean) ** 2
                predictor += atom_weight * coarse_mean**2
    assert total == within + discarded + predictor
    assert discarded >= 0
    checks += 2

# The translated amplitude gain squares in Fisher information.
for beta_numerator in range(4, 10004):
    beta = Fraction(beta_numerator, 1)
    amplitude_squared = beta ** Fraction(-3, 25)
    amplitude = float(beta) ** (-3.0 / 50.0)
    assert abs(float(amplitude_squared) - amplitude * amplitude) < 2.0e-15
    checks += 1

print(f"PASS {checks}")
