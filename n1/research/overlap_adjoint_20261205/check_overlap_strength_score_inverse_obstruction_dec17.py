#!/usr/bin/env python3
"""Checks for the physical strength-score inverse obstruction."""

import numpy as np


def quartet_log_density(A, u):
    H = A.conj().T @ A
    F = u * np.eye(H.shape[0]) + (1.0 - u) * H
    return np.linalg.slogdet(F)[1] / 4.0


def path_matrix(t):
    diagonal = np.diag(
        [
            0.22 + 0.08 * t + 0.11j,
            0.47 - 0.05 * t - 0.09j,
            0.68 + 0.03 * t + 0.04j,
            0.83 - 0.02 * t - 0.07j,
        ]
    )
    mixing = np.array(
        [
            [0, 1j, 0, 0],
            [1j, 0, 0.3, 0],
            [0, -0.3, 0, -0.4j],
            [0, 0, -0.4j, 0],
        ],
        dtype=complex,
    )
    return diagonal + 0.015 * t * mixing


def derivative(function, point, step):
    return (function(point + step) - function(point - step)) / (2.0 * step)


u = 0.27
t_step = 2.0e-5
u_step = 3.0e-5
A0 = path_matrix(0.0)
Aprime = derivative(path_matrix, 0.0, t_step)
H0 = A0.conj().T @ A0
Hprime = Aprime.conj().T @ A0 + A0.conj().T @ Aprime
F0 = u * np.eye(4) + (1.0 - u) * H0

lambda_of_u = lambda strength: derivative(
    lambda t: quartet_log_density(path_matrix(t), strength), 0.0, t_step
)
finite_difference = derivative(lambda_of_u, u, u_step)
exact_identity = -np.trace(np.linalg.solve(F0, np.linalg.solve(F0, Hprime))).real / 4.0
assert abs(finite_difference - exact_identity) < 2.0e-7

eigenvalues, eigenvectors = np.linalg.eigh(H0)
rotated = eigenvectors.conj().T @ Hprime @ eigenvectors
left_side = abs(exact_identity)
weighted_sum = np.sum(eigenvalues / (u + (1.0 - u) * eigenvalues) ** 4)
right_side = 0.5 * np.sqrt(weighted_sum) * np.linalg.norm(Aprime)
assert left_side <= right_side + 1.0e-12

v_optimizer = u / (3.0 * (1.0 - u))
scalar_value = v_optimizer / (u + (1.0 - u) * v_optimizer) ** 4
claimed_value = 27.0 / (256.0 * (1.0 - u)) * u ** (-3)
assert abs(scalar_value / claimed_value - 1.0) < 2.0e-15

large_u = 0.9
grid = np.linspace(0.0, 1.0, 10001)
large_u_values = grid / (large_u + (1.0 - large_u) * grid) ** 4
assert np.argmax(large_u_values) == len(grid) - 1
assert abs(large_u_values[-1] - 1.0) < 2.0e-15

target = 3.0 * np.sqrt(3.0) / 8.0
scaled_values = []
for y in (10.0, 100.0, 1000.0, 10000.0):
    strength = 3.0 / (y * y + 4.0)
    ratio = y * (y * y + 4.0) ** 2 / (8.0 * (1.0 + y * y))
    scaled = strength ** 1.5 * np.sqrt(1.0 - strength) * ratio
    scaled_values.append(scaled)
assert all(scaled_values[index] < scaled_values[index + 1] for index in range(3))
assert abs(scaled_values[-1] / target - 1.0) < 2.0e-8

print("PASS strength-score inverse obstruction")
print(f"identity finite_difference={finite_difference:.12e} exact={exact_identity:.12e}")
print(f"matrix bound left={left_side:.12e} right={right_side:.12e}")
print(f"optimizer ratio={scalar_value / claimed_value:.16f}")
print(f"endpoint optimizer at u=0.9 value={large_u_values[-1]:.16f}")
print("sharp scaled values=" + ", ".join(f"{value:.12e}" for value in scaled_values))
print(f"sharp limit={target:.12e}")
