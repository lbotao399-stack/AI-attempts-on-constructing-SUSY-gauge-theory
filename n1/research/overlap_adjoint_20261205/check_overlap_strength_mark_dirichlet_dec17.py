#!/usr/bin/env python3
"""Checks for the bounded-mark Dirichlet conversion."""

import mpmath as mp
import numpy as np

mp.mp.dps = 50


def positive_density(angle):
    return (
        mp.mpf("2.0")
        + mp.mpf("0.4") * mp.cos(angle)
        + mp.mpf("0.2") * mp.sin(2 * angle)
    )


def mark(angle):
    return (
        mp.mpf("0.5")
        + mp.mpf("0.2") * mp.sin(angle)
        + mp.mpf("0.1") * mp.cos(2 * angle)
    )


def mark_first(angle):
    return mp.mpf("0.2") * mp.cos(angle) - mp.mpf("0.2") * mp.sin(2 * angle)


def mark_second(angle):
    return -mp.mpf("0.2") * mp.sin(angle) - mp.mpf("0.4") * mp.cos(2 * angle)


def density_first(angle):
    return -mp.mpf("0.4") * mp.sin(angle) + mp.mpf("0.4") * mp.cos(2 * angle)


period = 2 * mp.pi
normalization = mp.quad(positive_density, [0, period])
mean_mark = (
    mp.quad(lambda angle: positive_density(angle) * mark(angle), [0, period])
    / normalization
)

dirichlet = mp.quad(
    lambda angle: positive_density(angle) * mark_first(angle) ** 2,
    [0, period],
)
uncentered_rhs = -mp.quad(
    lambda angle: positive_density(angle) * mark(angle) * mark_second(angle)
    + mark(angle) * density_first(angle) * mark_first(angle),
    [0, period],
)
centered_rhs = -mp.quad(
    lambda angle: positive_density(angle)
    * (mark(angle) - mean_mark)
    * mark_second(angle)
    + (mark(angle) - mean_mark)
    * density_first(angle)
    * mark_first(angle),
    [0, period],
)
assert abs(dirichlet - uncentered_rhs) < mp.mpf("1e-45")
assert abs(dirichlet - centered_rhs) < mp.mpf("1e-45")

A = dirichlet / normalization
V = mp.quad(
    lambda angle: positive_density(angle) * (mark(angle) - mean_mark) ** 2,
    [0, period],
) / normalization
H = mp.quad(
    lambda angle: positive_density(angle) * mark_second(angle) ** 2,
    [0, period],
) / normalization
I = mp.quad(
    lambda angle: density_first(angle) ** 2 / positive_density(angle),
    [0, period],
) / normalization
l_bound = mp.mpf("1.0")
quadratic_rhs = mp.sqrt(V * H) + l_bound * mp.sqrt(I * A)
assert A <= quadratic_rhs
root_bound = (
    l_bound * mp.sqrt(I)
    + mp.sqrt(l_bound**2 * I + 4 * mp.sqrt(V * H))
) / 2
assert mp.sqrt(A) <= root_bound

# Exact strength conversion on a finite complete quartet product.
u = mp.mpf("0.23")


def eigenvalues(angle):
    return (
        mp.mpf("0.25") + mp.mpf("0.08") * mp.cos(angle),
        mp.mpf("0.61") + mp.mpf("0.07") * mp.sin(2 * angle),
    )


def log_terminal_density(strength, angle):
    total = mp.mpf("0")
    for value in eigenvalues(angle):
        total += mp.log(value + strength * (1 - value))
    return total


def bounded_mark(strength, angle):
    total = mp.mpf("0")
    for value in eigenvalues(angle):
        total += strength * (1 - value) / (
            value + strength * (1 - value)
        )
    return total


angle = mp.mpf("0.71")
h = mp.mpf("1e-7")
q_finite = (
    mp.diff(lambda x: log_terminal_density(u + h, x), angle)
    - mp.diff(lambda x: log_terminal_density(u - h, x), angle)
) / (2 * h)
mark_derivative = mp.diff(lambda x: bounded_mark(u, x), angle)
assert abs(u * q_finite - mark_derivative) < mp.mpf("1e-12")

# Total variance retains a nonzero discarded conditional mean.
values = np.array([-0.8, 0.1, 1.4, 2.2, -0.5, 0.7])
weights = np.array([0.10, 0.15, 0.25, 0.12, 0.18, 0.20])
groups = np.array([0, 0, 0, 1, 1, 1])
mean = np.sum(weights * values)
total_variance = np.sum(weights * (values - mean) ** 2)
conditional_variance = 0.0
discarded_variance = 0.0
for group in (0, 1):
    mask = groups == group
    group_weight = np.sum(weights[mask])
    group_mean = np.sum(weights[mask] * values[mask]) / group_weight
    conditional_variance += np.sum(
        weights[mask] * (values[mask] - group_mean) ** 2
    )
    discarded_variance += group_weight * (group_mean - mean) ** 2
assert discarded_variance > 0
assert abs(total_variance - conditional_variance - discarded_variance) < 1e-14

print("PASS bounded-mark Dirichlet conversion")
print("Dirichlet integral=" + mp.nstr(dirichlet, 16))
print("uncentered RHS=" + mp.nstr(uncentered_rhs, 16))
print("centered RHS=" + mp.nstr(centered_rhs, 16))
print("normalized A=" + mp.nstr(A, 16))
print("quadratic RHS=" + mp.nstr(quadratic_rhs, 16))
print("root bound=" + mp.nstr(root_bound, 16))
print("u*q=" + mp.nstr(u * q_finite, 16))
print("X*m=" + mp.nstr(mark_derivative, 16))
print(
    "variance decomposition="
    f"{total_variance:.12e} = {conditional_variance:.12e}"
    f" + {discarded_variance:.12e}"
)
