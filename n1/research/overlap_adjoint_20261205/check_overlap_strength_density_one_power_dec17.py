#!/usr/bin/env python3
"""Checks for one-power cancellation in the complete strength density."""

import numpy as np


def circle(y):
    return 1.0 / (1.0 + 1j * y)


def circle_derivative(y, velocity):
    return -1j * velocity / (1.0 + 1j * y) ** 2


def sample_quantities(y_values, velocities, u):
    eigenvalues = np.array([abs(circle(y)) ** 2 for y in y_values])
    factors = u + (1.0 - u) * eigenvalues
    eigenvalue_derivatives = np.array(
        [
            2.0 * np.real(np.conj(circle(y)) * circle_derivative(y, velocity))
            for y, velocity in zip(y_values, velocities)
        ]
    )
    q = -np.sum(eigenvalue_derivatives / factors**2)
    density = np.prod(factors)
    full_hilbert_schmidt_squared = 4.0 * sum(
        abs(circle_derivative(y, velocity)) ** 2
        for y, velocity in zip(y_values, velocities)
    )
    correlated_bound = (
        full_hilbert_schmidt_squared
        * np.sum(
            eigenvalues
            / factors**3
            * np.array(
                [
                    np.prod(np.delete(factors, index))
                    for index in range(len(factors))
                ]
            )
        )
    )
    return density, q, full_hilbert_schmidt_squared, correlated_bound


u = 0.21
y_values = np.array([0.4, 1.1, 2.3])
velocities = np.array([0.7, -0.35, 0.2])
density, q, derivative_norm_squared, correlated_bound = sample_quantities(
    y_values, velocities, u
)
left_side = density * q * q
assert left_side <= correlated_bound + 1.0e-13

l = len(y_values)
n = 4 * l
coarse_bound = (
    n
    / (27.0 * (1.0 - u))
    * u ** (-2)
    * derivative_norm_squared
)
assert left_side <= coarse_bound + 1.0e-13

interior_v = u / (2.0 * (1.0 - u))
interior_value = interior_v / (u + (1.0 - u) * interior_v) ** 3
interior_claim = 4.0 / (27.0 * (1.0 - u)) * u ** (-2)
assert abs(interior_value / interior_claim - 1.0) < 2.0e-15

large_u = 0.9
grid = np.linspace(0.0, 1.0, 10001)
endpoint_values = grid / (large_u + (1.0 - large_u) * grid) ** 3
assert np.argmax(endpoint_values) == len(grid) - 1
assert abs(endpoint_values[-1] - 1.0) < 2.0e-15

sharp_scaled = []
for y in (10.0, 100.0, 1000.0, 10000.0):
    strength = 2.0 / (y * y + 3.0)
    v = 1.0 / (1.0 + y * y)
    factor = strength + (1.0 - strength) * v
    value = v / factor**3
    sharp_scaled.append(strength**2 * (1.0 - strength) * value)
target = 4.0 / 27.0
assert all(abs(value / target - 1.0) < 2.0e-12 for value in sharp_scaled)

# Exact numerical total-variance decomposition with a nonzero discarded mean.
q_samples = np.array([-1.4, 0.2, 1.1, 2.7, -0.3, 0.8])
weights = np.array([0.08, 0.12, 0.20, 0.18, 0.17, 0.25])
groups = np.array([0, 0, 0, 1, 1, 1])
mean = np.sum(weights * q_samples)
total_variance = np.sum(weights * (q_samples - mean) ** 2)
conditional_variance = 0.0
conditional_means = []
group_weights = []
for group in (0, 1):
    mask = groups == group
    group_weight = np.sum(weights[mask])
    group_mean = np.sum(weights[mask] * q_samples[mask]) / group_weight
    conditional_variance += np.sum(
        weights[mask] * (q_samples[mask] - group_mean) ** 2
    )
    group_weights.append(group_weight)
    conditional_means.append(group_mean)
discarded_mean_variance = sum(
    group_weight * (group_mean - mean) ** 2
    for group_weight, group_mean in zip(group_weights, conditional_means)
)
assert discarded_mean_variance > 0.0
assert abs(
    total_variance - conditional_variance - discarded_mean_variance
) < 2.0e-15

print("PASS complete-density one-power cancellation")
print(f"density-weighted left={left_side:.12e}")
print(f"correlated bound={correlated_bound:.12e}")
print(f"coarse bound={coarse_bound:.12e}")
print(f"interior optimizer ratio={interior_value / interior_claim:.16f}")
print(f"endpoint optimizer value={endpoint_values[-1]:.16f}")
print("sharp scaled values=" + ", ".join(f"{value:.12e}" for value in sharp_scaled))
print(f"sharp identity={target:.12e}")
print(
    "variance decomposition="
    f"{total_variance:.12e} = {conditional_variance:.12e}"
    f" + {discarded_mean_variance:.12e}"
)
