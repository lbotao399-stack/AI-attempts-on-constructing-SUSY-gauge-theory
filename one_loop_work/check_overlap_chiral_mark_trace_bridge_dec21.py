#!/usr/bin/env python3
"""Checks for the one-power chiral-mark to trace-event bridge."""

from fractions import Fraction
import math
import random

rng = random.Random(20261221)
checks = 0

# Exact Cauchy--Schwarz for eigenvalues of J^2.
for _ in range(100000):
    dimension = rng.randint(1, 64)
    values = [Fraction(rng.randint(0, 100000), 1000)
              for _ in range(dimension)]
    assert sum(values) ** 2 <= dimension * sum(x*x for x in values)
    checks += 1

# Pointwise implication (5), sampled throughout the permitted alpha window.
for _ in range(100000):
    N = 32 * rng.randint(1, 100)
    alpha = rng.choice((0.05, 0.1, 0.2, 0.3, 0.39))
    C0 = rng.randint(1, 1000) / 100.0
    mark = rng.randint(0, 1000000) / 1000.0
    dimension = 12 * N**4
    trace4 = 16 * mark + 3
    trace2 = rng.random() * math.sqrt(dimension * trace4)
    threshold = C0 * N**(2 + alpha)
    mark_threshold = C0*C0 * N**(2*alpha) / 192.0 - 3.0/16.0
    if trace2 > threshold:
        assert mark > mark_threshold - 1e-8
    checks += 1

# Quartet-count consequence (10).
for _ in range(100000):
    s = rng.randint(0, 100000) / 1000.0
    mark = rng.randint(0, 1000000) / 1000.0
    trace4 = rng.random() * (16 * mark + 3)
    count = rng.random() * ((1 + s*s)**2 / 4) * trace4
    bound = 4 * (1 + s*s)**2 * mark + Fraction(3, 4) * (1 + s*s)**2
    assert count <= float(bound) + 1e-8
    checks += 1

# Markov invoice on finite exact distributions.
for _ in range(10000):
    weights = [Fraction(rng.randint(1, 1000), 1) for _ in range(20)]
    total = sum(weights)
    weights = [w / total for w in weights]
    marks = [Fraction(rng.randint(0, 100000), 100) for _ in range(20)]
    threshold = Fraction(rng.randint(1, 100000), 100)
    probability = sum((w for w, x in zip(weights, marks)
                       if x > threshold), Fraction(0))
    mean = sum((w*x for w, x in zip(weights, marks)), Fraction(0))
    assert probability <= mean / threshold
    checks += 1

print(f"PASS {checks}")
