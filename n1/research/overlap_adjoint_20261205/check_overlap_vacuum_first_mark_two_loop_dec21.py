#!/usr/bin/env python3
"""Deterministic checks for the two-loop vacuum first-mark comparator."""

from __future__ import annotations

from fractions import Fraction
import math
import random


random.seed(305715)
checks = 0


def potential(theta: float) -> float:
    return (math.pi**2 / 12.0 - theta**2 / 2.0
            + theta**3 / (3.0 * math.pi))


def flat_height(cutoff: int, theta: float) -> float:
    return 2.0 * cutoff * math.sin(theta / (2.0 * cutoff))


def flat_mark(cutoff: int, theta: float) -> float:
    value = math.sin(theta / (2.0 * cutoff)) ** 2
    response = ((1.0 - value)
                / (1.0 - value + 4.0 * cutoff * cutoff * value))
    return 4.0 * response * response / (1.0 + 3.0 * response)


# Exact arithmetic in the analytic mean bound.
geometric_mass_lower = Fraction(7, 10)
flat_response_cap = Fraction(4, 13)
flat_mark_cap = 4 * flat_response_cap**2 / (1 + 3 * flat_response_cap)
mean_cap = 1 - geometric_mass_lower * (1 - flat_mark_cap)
assert flat_mark_cap == Fraction(832, 4225)
assert mean_cap == Fraction(18499, 42250)
assert mean_cap < Fraction(4, 9)
checks += 3

# The exact geometric tail is (4+3*pi)/(6*pi), and it exceeds 7/10
# because pi < 10/3.
exact_geometric_mass = (4.0 + 3.0 * math.pi) / (6.0 * math.pi)
assert exact_geometric_mass > 0.7
checks += 1

# Potential monotonicity, finite-N height floor and mark cap.
for cutoff in (36, 48, 96, 192, 768, 3072):
    previous_potential = potential(0.0)
    previous_mark = flat_mark(cutoff, 0.0)
    for index in range(1, 8193):
        theta = math.pi * index / 8192.0
        current_potential = potential(theta)
        current_mark = flat_mark(cutoff, theta)
        assert current_potential <= previous_potential + 2.0e-15
        assert current_mark <= previous_mark + 2.0e-15
        previous_potential = current_potential
        previous_mark = current_mark
        checks += 2
    assert flat_height(cutoff, math.pi / 2.0) > 1.5
    assert flat_mark(cutoff, math.pi / 2.0) < float(flat_mark_cap)
    checks += 2

# One- and two-loop reference quadrature.  These values are diagnostics;
# the proof uses only monotonicity and exact trigonometric integrals.
for cutoff in (36, 96, 384, 1536):
    for multiplier in (35.0 / 36.0, 1.0):
        count = 65536
        total = 0.0
        marked = 0.0
        tail = 0.0
        for index in range(count):
            theta = math.pi * (index + 0.5) / count
            weight = (math.cos(theta / 2.0) ** 2
                      * math.sin(theta / 2.0) ** 4
                      * math.exp(-multiplier * potential(theta)))
            total += weight
            marked += weight * flat_mark(cutoff, theta)
            if theta >= math.pi / 2.0:
                tail += weight
        mean = marked / total
        probability = tail / total
        assert 0.12 < mean < 0.13
        assert probability > exact_geometric_mass
        assert mean < 4.0 / 9.0
        checks += 3

# Exact transfer arithmetic used in the theorem.
for denominator in range(1, 1001):
    comparison_mass = Fraction(1, denominator)
    holonomy_floor = Fraction(7, 10) * comparison_mass
    variance_budget = Fraction(7, 80) * comparison_mass
    surviving_mass = holonomy_floor - 4 * variance_budget
    mark_margin = Fraction(3, 5) * surviving_mass
    assert surviving_mass == Fraction(7, 20) * comparison_mass
    assert mark_margin == Fraction(21, 100) * comparison_mass
    checks += 2

# Finite probability-space stress test of the holonomy-plus-displacement
# implication.  Values on the safe event have flat height at least 3/2.
for _ in range(50000):
    atom_count = random.randint(4, 30)
    probabilities = [Fraction(random.randint(1, 100), 1)
                     for _ in range(atom_count)]
    normalization = sum(probabilities)
    probabilities = [item / normalization for item in probabilities]
    safe = [random.choice((False, True)) for _ in range(atom_count)]
    if not any(safe):
        safe[0] = True
    flat = [Fraction(random.randint(150, 300), 100) if is_safe
            else Fraction(random.randint(0, 300), 100)
            for is_safe in safe]
    actual = [Fraction(random.randint(0, 300), 100)
              for _ in range(atom_count)]
    displacement = [max(Fraction(0), reference - observed)
                    for reference, observed in zip(flat, actual)]
    bad_safe_mass = sum(
        probability for probability, is_safe, observed
        in zip(probabilities, safe, actual)
        if is_safe and observed < 1
    )
    localized_square = sum(
        probability * shift * shift
        for probability, is_safe, shift
        in zip(probabilities, safe, displacement) if is_safe
    )
    assert bad_safe_mass <= 4 * localized_square
    checks += 1

# Nested conditional Pythagoras, including the discarded-mean variance.
for _ in range(25000):
    coarse_count = random.randint(2, 5)
    middle_count = random.randint(2, 5)
    fine_count = random.randint(2, 6)
    values = [[[Fraction(random.randint(0, 200), 100)
                for _ in range(fine_count)]
               for _ in range(middle_count)]
              for _ in range(coarse_count)]
    safe_coarse = [random.choice((False, True)) for _ in range(coarse_count)]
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
        if not safe_coarse[coarse]:
            continue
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

# Two-loop running coefficient remains positive and above 35/36.
for cutoff in range(36, 20000):
    multiplier = 1.0 - 3.0 / (4.0 * math.pi**2 * math.log(cutoff))
    assert 35.0 / 36.0 < multiplier < 1.0
    checks += 1

print(f"PASS {checks}")
