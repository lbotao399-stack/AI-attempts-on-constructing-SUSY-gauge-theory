#!/usr/bin/env python3
"""Exact finite checks for the dimension-free scalar prediction budget."""

from fractions import Fraction
from itertools import product


def require(condition: bool, label: str) -> None:
    if not condition:
        raise AssertionError(label)


def add(z, w):
    return (z[0] + w[0], z[1] + w[1])


def subtract(z, w):
    return (z[0] - w[0], z[1] - w[1])


def divide(z, n):
    return (z[0] / n, z[1] / n)


def norm_squared(z):
    return z[0] * z[0] + z[1] * z[1]


def mean(values):
    total = (Fraction(0), Fraction(0))
    for value in values:
        total = add(total, value)
    return divide(total, len(values))


triples = [
    (3, 4, 5), (5, 12, 13), (8, 15, 17), (7, 24, 25),
    (20, 21, 29), (12, 35, 37), (9, 40, 41), (28, 45, 53),
]


def circle_value(p, q, r):
    denominator = r * r
    value = (Fraction(q * q, denominator), Fraction(-p * q, denominator))
    singular = Fraction(q, r)
    require(norm_squared(value) == singular * singular, "rational circle")
    require(value[0] == norm_squared(value), "circle identity")
    return value, singular


samples = []
for index, (theta, fine, residual) in enumerate(product(range(2), repeat=3)):
    value, singular = circle_value(*triples[index])
    samples.append((theta, fine, residual, value, singular))

flat_value = {}
flat_singular = {}
for theta, triple in enumerate([(3, 4, 5), (5, 12, 13)]):
    flat_value[theta], flat_singular[theta] = circle_value(*triple)

mean_fine_scalar = {}
mean_theta_scalar = {}
mean_fine_matrix = {}
mean_theta_matrix = {}
for theta, fine in product(range(2), repeat=2):
    subset = [sample for sample in samples
              if sample[0] == theta and sample[1] == fine]
    mean_fine_scalar[(theta, fine)] = sum(
        (sample[4] for sample in subset), Fraction(0)) / len(subset)
    mean_fine_matrix[(theta, fine)] = mean([sample[3] for sample in subset])
for theta in range(2):
    subset = [sample for sample in samples if sample[0] == theta]
    mean_theta_scalar[theta] = sum(
        (sample[4] for sample in subset), Fraction(0)) / len(subset)
    mean_theta_matrix[theta] = mean([sample[3] for sample in subset])

scalar_total = Fraction(0)
scalar_within = Fraction(0)
scalar_discarded = Fraction(0)
scalar_bias = Fraction(0)
matrix_total = Fraction(0)
matrix_within = Fraction(0)

for theta, fine, _, value, singular in samples:
    scalar_total += (singular - flat_singular[theta]) ** 2
    scalar_within += (singular - mean_fine_scalar[(theta, fine)]) ** 2
    scalar_discarded += (
        mean_fine_scalar[(theta, fine)] - mean_theta_scalar[theta]) ** 2
    scalar_bias += (mean_theta_scalar[theta] - flat_singular[theta]) ** 2
    matrix_total += norm_squared(subtract(value, flat_value[theta]))
    matrix_within += norm_squared(
        subtract(value, mean_fine_matrix[(theta, fine)]))

count = len(samples)
scalar_total /= count
scalar_within /= count
scalar_discarded /= count
scalar_bias /= count
matrix_total /= count
matrix_within /= count

require(scalar_total == scalar_within + scalar_discarded + scalar_bias,
        "scalar three-term Pythagoras")
require(scalar_total <= matrix_total, "scalar budget below matrix budget")
require(scalar_within <= matrix_within, "scalar variance below matrix variance")

for key, conditional_mean in mean_fine_matrix.items():
    subset = [sample[3] for sample in samples
              if (sample[0], sample[1]) == key]
    direct = sum((norm_squared(subtract(value, conditional_mean))
                  for value in subset), Fraction(0)) / len(subset)
    circle_variance = conditional_mean[0] - norm_squared(conditional_mean)
    require(direct == circle_variance, "matrix circle variance")

for theta, _, _, _, singular in samples:
    downward = max(flat_singular[theta] - singular, Fraction(0))
    require(downward * downward
            <= (singular - flat_singular[theta]) ** 2,
            "downward displacement")

require(152 * 152 == 23104, "event coefficient")
require(Fraction(1, 375) - Fraction(1, 750) == Fraction(1, 750),
        "event probability split")

print("PASS 37")
