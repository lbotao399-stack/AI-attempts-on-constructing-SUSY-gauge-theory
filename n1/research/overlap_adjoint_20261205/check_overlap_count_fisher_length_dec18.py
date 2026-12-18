#!/usr/bin/env python3
"""Checks the anchored conditional-count Fisher-length criterion."""

import math

import numpy as np


rng = np.random.default_rng(2026121802)
nodes, weights = np.polynomial.legendre.leggauss(256)
times = (nodes + 1.0) / 2.0
weights = weights / 2.0


# Sharp two-count path from the safe-flat mark m=1/16.
endpoint_strength = 0.23
eta = 0.37
initial_angle = math.asin(0.25)
length_limit = math.acos(0.25) - eta


def sharp_probabilities(time):
    angle = initial_angle + length_limit * time
    return np.array([math.cos(angle) ** 2, math.sin(angle) ** 2])


initial_probabilities = sharp_probabilities(0.0)
endpoint_probabilities = sharp_probabilities(1.0)
assert abs(initial_probabilities[1] - 1.0 / 16.0) < 1.0e-15
assert abs(endpoint_probabilities[0] - math.sin(eta) ** 2) < 1.0e-15
sharp_fisher = 4.0 * length_limit**2
sharp_length = 0.5 * math.sqrt(sharp_fisher)
assert abs(sharp_length - length_limit) < 1.0e-15


# A fourth-order common body zero cancels exactly from the conditional Fisher
# information.  The normalized square-root count vector remains smooth.
common_zero = 0.41
for time in np.linspace(0.03, 0.97, 101):
    if abs(time - common_zero) < 1.0e-8:
        continue
    angle = initial_angle + length_limit * time
    angle_derivative = length_limit
    probabilities = np.array([math.cos(angle) ** 2, math.sin(angle) ** 2])
    probability_derivatives = np.array(
        [
            -math.sin(2.0 * angle) * angle_derivative,
            math.sin(2.0 * angle) * angle_derivative,
        ]
    )
    common = (time - common_zero) ** 4
    common_derivative = 4.0 * (time - common_zero) ** 3
    coefficients = np.array(
        [common * probabilities[0], common * probabilities[1] / endpoint_strength]
    )
    coefficient_derivatives = np.array(
        [
            common_derivative * probabilities[0]
            + common * probability_derivatives[0],
            (
                common_derivative * probabilities[1]
                + common * probability_derivatives[1]
            )
            / endpoint_strength,
        ]
    )
    endpoint_density = coefficients[0] + endpoint_strength * coefficients[1]
    endpoint_density_derivative = (
        coefficient_derivatives[0]
        + endpoint_strength * coefficient_derivatives[1]
    )
    coefficient_fisher_density = (
        coefficient_derivatives[0] ** 2 / coefficients[0]
        + endpoint_strength * coefficient_derivatives[1] ** 2 / coefficients[1]
        - endpoint_density_derivative**2 / endpoint_density
    )
    assert abs(coefficient_fisher_density - endpoint_density * sharp_fisher) < (
        2.0e-9 * max(1.0, endpoint_density * sharp_fisher)
    )


# Random analytic positive count paths: spherical endpoint distance never
# exceeds one half of the integrated Fisher speed.
random_path_cases = 0
largest_distance_ratio = 0.0
for dimension in range(2, 13):
    for _ in range(25):
        linear = rng.normal(0.0, 0.7, dimension)
        quadratic = rng.normal(0.0, 0.25, dimension)

        def vector_and_derivative(time):
            raw = np.exp(linear * time + quadratic * time**2)
            raw_derivative = raw * (linear + 2.0 * quadratic * time)
            norm = float(np.linalg.norm(raw))
            inner = float(np.dot(raw, raw_derivative))
            vector = raw / norm
            derivative = raw_derivative / norm - raw * inner / norm**3
            return vector, derivative

        start, _ = vector_and_derivative(0.0)
        finish, _ = vector_and_derivative(1.0)
        distance = math.acos(float(np.clip(np.dot(start, finish), -1.0, 1.0)))
        length = 0.0
        for time, weight in zip(times, weights):
            _, derivative = vector_and_derivative(float(time))
            length += float(weight) * float(np.linalg.norm(derivative))
        assert distance <= length + 2.0e-12
        if length > 0.0:
            largest_distance_ratio = max(largest_distance_ratio, distance / length)
        random_path_cases += 1


# Discrete complete endpoint laws verify event -> normalization -> strength-one
# extrapolation with all count sectors retained.
event_cases = 0
for count_degree in range(2, 12):
    for _ in range(50):
        sample_count = 80
        endpoint_densities = rng.uniform(0.2, 2.0, sample_count)
        event_mask = rng.random(sample_count) < 0.35
        zero_probabilities = np.empty(sample_count)
        zero_probabilities[event_mask] = rng.uniform(
            math.sin(eta) ** 2, 0.95, np.sum(event_mask)
        )
        zero_probabilities[~event_mask] = rng.uniform(
            0.0, math.sin(eta) ** 2, np.sum(~event_mask)
        )
        conditional_counts = np.zeros((sample_count, count_degree + 1))
        conditional_counts[:, 0] = zero_probabilities
        tails = rng.dirichlet(np.ones(count_degree), size=sample_count)
        conditional_counts[:, 1:] = (
            (1.0 - zero_probabilities)[:, None] * tails
        )
        powers = endpoint_strength ** np.arange(count_degree + 1)
        coefficients = endpoint_densities[:, None] * conditional_counts / powers
        endpoint_partition = float(np.sum(endpoint_densities))
        vacuum_partition = float(np.sum(coefficients[:, 0]))
        strength_one_partition = float(np.sum(coefficients))
        event_probability = float(
            np.sum(endpoint_densities[event_mask]) / endpoint_partition
        )
        assert vacuum_partition / endpoint_partition + 1.0e-14 >= (
            event_probability * math.sin(eta) ** 2
        )
        epsilon = (
            endpoint_strength**count_degree
            * event_probability
            * math.sin(eta) ** 2
        )
        assert vacuum_partition / strength_one_partition + 1.0e-14 >= epsilon
        event_cases += 1


# Markov supplier in (22): the empirical good short-action probability is
# bounded below by gamma-M/(4q^2).
markov_cases = 0
for _ in range(500):
    sample_count = 200
    good = rng.random(sample_count) < rng.uniform(0.4, 0.9)
    actions = rng.gamma(shape=1.2, scale=0.4, size=sample_count)
    gamma = float(np.mean(good))
    mean_good_action = float(np.mean(actions * good))
    actual = float(np.mean(good & (actions <= 4.0 * length_limit**2)))
    lower = gamma - mean_good_action / (4.0 * length_limit**2)
    assert actual + 1.0e-14 >= lower
    markov_cases += 1


# The terminal probability constant epsilon/(2-epsilon) is sharp in the
# limit of a two-point [0,1] variable whose lower atom approaches epsilon/2.
for epsilon in np.linspace(0.01, 0.95, 100):
    lower_atom = epsilon / 2.0 - 1.0e-9
    upper_probability = (epsilon - lower_atom) / (1.0 - lower_atom)
    claimed_probability = epsilon / (2.0 - epsilon)
    assert upper_probability >= claimed_probability
    assert upper_probability - claimed_probability < 2.0e-8


print("PASS anchored count-Fisher length")
print(f"sharp length={sharp_length:.15f}")
print(f"sharp endpoint nu0={endpoint_probabilities[0]:.15f}")
print(f"random analytic paths={random_path_cases}")
print(f"largest distance/length={largest_distance_ratio:.12f}")
print(f"complete endpoint-law cases={event_cases}")
print(f"Markov supplier cases={markov_cases}")
