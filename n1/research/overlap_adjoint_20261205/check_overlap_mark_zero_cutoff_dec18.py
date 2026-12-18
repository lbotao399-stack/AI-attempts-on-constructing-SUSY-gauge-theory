#!/usr/bin/env python3
"""Checks for the rational common-zero cutoff."""

import mpmath as mp

mp.mp.dps = 50


def density(angle):
    return 1 - mp.cos(angle)


def density_first(angle):
    return mp.sin(angle)


def density_second(angle):
    return mp.cos(angle)


def mark(angle):
    return mp.mpf("0.5") + mp.mpf("0.2") * mp.sin(angle)


def mark_first(angle):
    return mp.mpf("0.2") * mp.cos(angle)


def mark_second(angle):
    return -mp.mpf("0.2") * mp.sin(angle)


period = 2 * mp.pi
Z = mp.quad(density, [0, period])
mean_mark = mp.quad(lambda x: density(x) * mark(x), [0, period]) / Z
A = mp.quad(lambda x: density(x) * mark_first(x) ** 2, [0, period]) / Z
H = mp.quad(lambda x: density(x) * mark_second(x) ** 2, [0, period]) / Z
V = (
    mp.quad(
        lambda x: density(x) * (mark(x) - mean_mark) ** 2,
        [0, period],
    )
    / Z
)


def fisher_integrand(angle):
    value = density(angle)
    if abs(value) < mp.mpf("1e-45"):
        return mp.mpf("2")
    return density_first(angle) ** 2 / value


I = mp.quad(fisher_integrand, [0, period]) / Z
assert I <= 2 * 1 * period / Z

epsilons = [mp.mpf(10) ** (-power) for power in (1, 2, 3, 4, 5, 6)]
A_values = []
J_values = []
identity_errors = []
for epsilon in epsilons:
    def cutoff(angle):
        value = density(angle)
        return value / (value + epsilon)

    def cutoff_first(angle):
        value = density(angle)
        return epsilon * density_first(angle) / (value + epsilon) ** 2

    A_epsilon = (
        mp.quad(
            lambda x: cutoff(x) * density(x) * mark_first(x) ** 2,
            [0, period],
        )
        / Z
    )
    J_epsilon = (
        mp.quad(
            lambda x: epsilon**2
            * density_first(x) ** 2
            / (density(x) + epsilon) ** 3,
            [0, period],
        )
        / Z
    )
    rhs = -mp.quad(
        lambda x: cutoff(x)
        * density(x)
        * (mark(x) - mean_mark)
        * mark_second(x)
        + cutoff(x)
        * (mark(x) - mean_mark)
        * density_first(x)
        * mark_first(x)
        + density(x)
        * cutoff_first(x)
        * (mark(x) - mean_mark)
        * mark_first(x),
        [0, period],
    ) / Z
    A_values.append(A_epsilon)
    J_values.append(J_epsilon)
    identity_errors.append(abs(A_epsilon - rhs))
    assert J_epsilon <= mp.mpf(4) / 27 * I + mp.mpf("1e-45")
    assert A_epsilon <= mp.sqrt(V * H) + (
        mp.sqrt(I) + mp.sqrt(J_epsilon)
    ) * mp.sqrt(A_epsilon)

assert all(A_values[index] < A_values[index + 1] for index in range(5))
assert all(J_values[index] > J_values[index + 1] for index in range(5))
assert max(identity_errors) < mp.mpf("1e-45")
assert abs(A_values[-1] - A) < mp.mpf("1e-4")

root_bound = (
    mp.sqrt(I) + mp.sqrt(I + 4 * mp.sqrt(V * H))
) / 2
assert mp.sqrt(A) <= root_bound

# The cutoff scalar multiplier has exact maximum 4/27 at p/epsilon=1/2.
optimizer = mp.mpf("0.5") / mp.mpf("1.5") ** 3
assert abs(optimizer - mp.mpf(4) / 27) < mp.mpf("1e-49")

print("PASS rational common-zero cutoff")
print("Z=" + mp.nstr(Z, 16))
print("I=" + mp.nstr(I, 16))
print("A=" + mp.nstr(A, 16))
print("H=" + mp.nstr(H, 16))
print("V=" + mp.nstr(V, 16))
print("A_epsilon=" + ", ".join(mp.nstr(value, 12) for value in A_values))
print("J_epsilon=" + ", ".join(mp.nstr(value, 12) for value in J_values))
print("max identity error=" + mp.nstr(max(identity_errors), 8))
print("root bound=" + mp.nstr(root_bound, 16))
