#!/usr/bin/env python3
"""Exact finite checks for terminal displacement prediction identities."""

from fractions import Fraction
from itertools import product
from math import sqrt


def require(condition: bool, label: str) -> None:
    if not condition:
        raise AssertionError(label)


def conjugate(z):
    return (z[0], -z[1])


def add(z, w):
    return (z[0] + w[0], z[1] + w[1])


def subtract(z, w):
    return (z[0] - w[0], z[1] - w[1])


def multiply(z, w):
    return (z[0] * w[0] - z[1] * w[1],
            z[0] * w[1] + z[1] * w[0])


def divide_integer(z, n):
    return (z[0] / n, z[1] / n)


def squared_norm(z):
    return z[0] * z[0] + z[1] * z[1]


def circle_value(y):
    # 1/(1+i y) = (1-i y)/(1+y^2), using exact rational pairs.
    return (Fraction(1, 1 + y * y), Fraction(-y, 1 + y * y))


# Two holonomy cells, two finer conditioning cells, and two residual histories.
# Every scalar entry is a one-dimensional exact terminal-circle fixture.
samples = []
for theta, fine, residual in product(range(2), range(2), range(2)):
    y = 1 + 2 * theta + fine - residual
    samples.append((theta, fine, residual, circle_value(y)))


def mean(values):
    total = (Fraction(0), Fraction(0))
    for value in values:
        total = add(total, value)
    return divide_integer(total, len(values))


mean_fine = {}
mean_theta = {}
for theta, fine in product(range(2), range(2)):
    mean_fine[(theta, fine)] = mean(
        [value for t, f, _, value in samples if t == theta and f == fine])
for theta in range(2):
    mean_theta[theta] = mean(
        [value for t, _, _, value in samples if t == theta])

flat = {0: circle_value(2), 1: circle_value(4)}

left = Fraction(0)
within = Fraction(0)
discarded = Fraction(0)
bias = Fraction(0)
for theta, fine, _, value in samples:
    left += squared_norm(subtract(value, flat[theta]))
    within += squared_norm(subtract(value, mean_fine[(theta, fine)]))
    discarded += squared_norm(subtract(mean_fine[(theta, fine)],
                                        mean_theta[theta]))
    bias += squared_norm(subtract(mean_theta[theta], flat[theta]))

count = len(samples)
left /= count
within /= count
discarded /= count
bias /= count
require(left == within + discarded + bias, "three-term Pythagoras")

# Exact terminal-circle variance identity: Re M - |M|^2.
for key, conditional_mean in mean_fine.items():
    values = [value for theta, fine, _, value in samples
              if (theta, fine) == key]
    direct = sum((squared_norm(subtract(value, conditional_mean))
                  for value in values), Fraction(0)) / len(values)
    circle_variance = conditional_mean[0] - squared_norm(conditional_mean)
    require(direct == circle_variance, "conditional circle variance")

# Scalar singular-value Lipschitz and downward-displacement domination.
for _, _, _, value in samples:
    for flat_value in flat.values():
        singular = sqrt(float(squared_norm(value)))
        flat_singular = sqrt(float(squared_norm(flat_value)))
        displacement = max(flat_singular - singular, 0.0)
        distance = sqrt(float(squared_norm(subtract(flat_value, value))))
        require(displacement <= distance + 1.0e-15,
                "scalar singular-value Lipschitz")

# Event-budget constants inherited by substitution from #720.
require(152 * 152 == 23104, "terminal displacement coefficient")
require(Fraction(1, 375) - Fraction(1, 750) == Fraction(1, 750),
        "terminal probability split")

print("PASS 23")
