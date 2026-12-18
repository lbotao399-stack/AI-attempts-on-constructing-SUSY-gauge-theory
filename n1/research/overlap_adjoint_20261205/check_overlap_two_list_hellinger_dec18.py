#!/usr/bin/env python3
"""Checks the complete-law two-list Hellinger criterion."""

import math

import numpy as np


rng = np.random.default_rng(2026121803)
eta = 0.36
q_eta = math.acos(0.25) - eta
c_eta = math.cos(q_eta)
endpoint_strength = 0.27


def affinity(left, right):
    return float(np.sum(np.sqrt(left * right)))


def mismatch(left, right):
    return float(np.sum((np.sqrt(left) - np.sqrt(right)) ** 2))


# Sharp two-dimensional sphere fixture: equality in the flat anchor and in
# the terminal zero-count conclusion.
predictor_angle = math.asin(0.25)
actual_angle = predictor_angle + q_eta
predictor = np.array(
    [math.cos(predictor_angle) ** 2, math.sin(predictor_angle) ** 2]
)
actual = np.array([math.cos(actual_angle) ** 2, math.sin(actual_angle) ** 2])
assert abs(predictor[1] - 1.0 / 16.0) < 1.0e-15
assert abs(affinity(predictor, actual) - c_eta) < 1.0e-15
assert abs(actual[0] - math.sin(eta) ** 2) < 1.0e-15


# Random pointwise tests with varying safe-flat physical predictor lists,
# including exact zero count sectors.
pointwise_cases = 0
for dimension in range(2, 18):
    for _ in range(300):
        tail_mass = rng.uniform(0.0, 1.0 / 16.0)
        predictor_list = np.zeros(dimension)
        predictor_list[0] = 1.0 - tail_mass
        if dimension > 1 and tail_mass > 0.0:
            active = rng.random(dimension - 1) > 0.25
            if not np.any(active):
                active[rng.integers(0, dimension - 1)] = True
            tail = rng.dirichlet(np.ones(int(np.sum(active)))) * tail_mass
            predictor_list[1:][active] = tail
        actual_list = rng.dirichlet(np.ones(dimension))
        value = affinity(predictor_list, actual_list)
        if value >= c_eta - 1.0e-14:
            assert actual_list[0] + 2.0e-14 >= math.sin(eta) ** 2
        pointwise_cases += 1


# The bounded-variable probability estimate in (8), with arbitrary sample
# weights and affinities.
probability_cases = 0
for _ in range(1000):
    sample_count = 100
    weights = rng.uniform(0.01, 2.0, sample_count)
    weights /= np.sum(weights)
    values = rng.uniform(0.0, 1.0, sample_count)
    mean_value = float(np.sum(weights * values))
    h_squared = 2.0 * (1.0 - mean_value)
    lower = 1.0 - h_squared / (2.0 * (1.0 - c_eta))
    actual_probability = float(np.sum(weights[values >= c_eta]))
    assert actual_probability + 2.0e-14 >= lower
    probability_cases += 1


# Complete discrete endpoint laws.  Predictor lists vary sample by sample;
# actual lists are small Hellinger perturbations, and every count coefficient
# is retained in the strength-one partition function.
endpoint_cases = 0
smallest_margin = 1.0
for degree in range(2, 13):
    for _ in range(60):
        sample_count = 70
        endpoint_densities = rng.uniform(0.2, 1.8, sample_count)
        predictor_lists = np.zeros((sample_count, degree + 1))
        actual_lists = np.zeros_like(predictor_lists)
        for sample in range(sample_count):
            tail_mass = rng.uniform(0.0, 1.0 / (16.0 * degree))
            predictor_lists[sample, 0] = 1.0 - degree * tail_mass
            predictor_lists[sample, 1:] = tail_mass
            perturbation = rng.dirichlet(np.ones(degree + 1))
            mixing = rng.uniform(0.0, 0.015)
            actual_lists[sample] = (
                (1.0 - mixing) * predictor_lists[sample]
                + mixing * perturbation
            )
        powers = endpoint_strength ** np.arange(degree + 1)
        coefficients = endpoint_densities[:, None] * actual_lists / powers
        endpoint_partition = float(np.sum(endpoint_densities))
        vacuum_partition = float(np.sum(coefficients[:, 0]))
        strength_one_partition = float(np.sum(coefficients))
        sample_affinities = np.sum(
            np.sqrt(predictor_lists * actual_lists), axis=1
        )
        mean_affinity = float(
            np.sum(endpoint_densities * sample_affinities) / endpoint_partition
        )
        h_squared = 2.0 * (1.0 - mean_affinity)
        delta = 1.0 - h_squared / (2.0 * (1.0 - c_eta))
        assert delta > 0.0
        smallest_margin = min(smallest_margin, delta)
        event = sample_affinities >= c_eta
        event_probability = float(
            np.sum(endpoint_densities[event]) / endpoint_partition
        )
        assert event_probability + 2.0e-14 >= delta
        assert vacuum_partition / endpoint_partition + 2.0e-14 >= (
            delta * math.sin(eta) ** 2
        )
        epsilon = endpoint_strength**degree * delta * math.sin(eta) ** 2
        assert vacuum_partition / strength_one_partition + 2.0e-14 >= epsilon
        endpoint_cases += 1


# Prediction interface (17) and total-variation fallback (18), including
# lists with zero entries.
prediction_cases = 0
for dimension in range(2, 20):
    for _ in range(100):
        first = rng.dirichlet(np.ones(dimension))
        middle = rng.dirichlet(np.ones(dimension))
        last = rng.dirichlet(np.ones(dimension))
        if rng.random() < 0.3:
            first[rng.integers(0, dimension)] = 0.0
            first /= np.sum(first)
        direct = mismatch(first, last)
        two_stage = 2.0 * mismatch(first, middle) + 2.0 * mismatch(middle, last)
        total_variation_l1 = float(np.sum(np.abs(first - last)))
        assert direct <= two_stage + 2.0e-14
        assert direct <= total_variation_l1 + 2.0e-14
        prediction_cases += 1


# The terminal probability constant is the sharp bounded-variable lower
# bound; a two-point law approaches it from above.
for epsilon in np.linspace(0.01, 0.95, 100):
    lower_atom = epsilon / 2.0 - 1.0e-9
    upper_probability = (epsilon - lower_atom) / (1.0 - lower_atom)
    claimed = epsilon / (2.0 - epsilon)
    assert upper_probability >= claimed
    assert upper_probability - claimed < 2.0e-8


print("PASS complete-law two-list Hellinger criterion")
print(f"c_eta={c_eta:.15f}")
print(f"sharp nu0={actual[0]:.15f}")
print(f"pointwise sphere cases={pointwise_cases}")
print(f"bounded-variable cases={probability_cases}")
print(f"complete endpoint-law cases={endpoint_cases}")
print(f"smallest positive delta={smallest_margin:.12f}")
print(f"prediction-interface cases={prediction_cases}")
