#!/usr/bin/env python3
"""Checks for chiral crossing spectral averaging."""

import mpmath as mp

mp.mp.dps = 50


def mixed_score(theta, u, tau, theta_dot, tau_dot):
    denominator = theta * theta + u * tau * tau
    return (
        2
        * theta
        * tau
        * (theta * tau_dot - tau * theta_dot)
        / denominator**2
    )


u = mp.mpf("0.017")
tau = mp.mpf("0.43")
theta_dot = mp.mpf("1.7")
tau_dot = mp.mpf("-0.28")

# Finite-difference verification of the mixed derivative.
theta = mp.mpf("0.37")
h = mp.mpf("1e-8")


def path_score(strength):
    numerator = 2 * (theta * theta_dot + strength * tau * tau_dot)
    denominator = theta * theta + strength * tau * tau
    return numerator / denominator


finite_difference = (path_score(u + h) - path_score(u - h)) / (2 * h)
exact_score = mixed_score(theta, u, tau, theta_dot, tau_dot)
assert abs(finite_difference - exact_score) < mp.mpf("1e-12")


def constant_spectator_integrand(value):
    density = value * value + u * tau * tau
    score = mixed_score(value, u, tau, theta_dot, tau_dot)
    return density * score * score


constant_integral = mp.quad(
    constant_spectator_integrand, [-mp.inf, 0, mp.inf]
)
constant_claim = (
    mp.pi * tau * theta_dot**2 / (2 * u ** mp.mpf("1.5"))
    + 3 * mp.pi * tau * tau_dot**2 / (2 * mp.sqrt(u))
)
assert abs(constant_integral / constant_claim - 1) < mp.mpf("1e-40")

# A nonsymmetric bounded spectator tests the sign-free bound.
G = mp.mpf("0.9")


def spectator(value):
    return mp.mpf("0.6") + mp.mpf("0.3") * mp.tanh(value)


def nonsymmetric_integrand(value):
    density = spectator(value) * (value * value + u * tau * tau)
    score = mixed_score(value, u, tau, theta_dot, tau_dot)
    return density * score * score


nonsymmetric_integral = mp.quad(
    nonsymmetric_integrand, [-mp.inf, 0, mp.inf]
)
sign_free_claim = G * (
    mp.pi * tau * theta_dot**2 / u ** mp.mpf("1.5")
    + 3 * mp.pi * tau * tau_dot**2 / mp.sqrt(u)
)
assert nonsymmetric_integral <= sign_free_claim

# Fibre-dependent velocities are controlled by their fibre suprema.
def theta_dot_field(value):
    return mp.mpf("1.0") + mp.mpf("0.2") * mp.tanh(value)


def tau_dot_field(value):
    return mp.mpf("-0.28") + mp.mpf("0.1") * mp.tanh(value)


def variable_direction_integrand(value):
    density = spectator(value) * (value * value + u * tau * tau)
    score = mixed_score(
        value,
        u,
        tau,
        theta_dot_field(value),
        tau_dot_field(value),
    )
    return density * score * score


variable_direction_integral = mp.quad(
    variable_direction_integrand, [-mp.inf, 0, mp.inf]
)
variable_direction_bound = G * (
    mp.pi * tau * mp.mpf("1.2") ** 2 / u ** mp.mpf("1.5")
    + 3 * mp.pi * tau * mp.mpf("0.38") ** 2 / mp.sqrt(u)
)
assert variable_direction_integral <= variable_direction_bound

# Constant visibility: exact square-root Fisher gain.
constant_visibility_integral = mp.quad(
    lambda value: (value * value + u * tau * tau)
    * mixed_score(value, u, tau, 1, 0) ** 2,
    [-mp.inf, 0, mp.inf],
)
constant_visibility_claim = mp.pi * tau / (2 * u ** mp.mpf("1.5"))
assert abs(
    constant_visibility_integral / constant_visibility_claim - 1
) < mp.mpf("1e-40")
fisher_scaled = u * u * constant_visibility_integral
fisher_claim = mp.pi * tau * mp.sqrt(u) / 2
assert abs(fisher_scaled / fisher_claim - 1) < mp.mpf("1e-40")

print("PASS chiral crossing spectral average")
print("mixed finite difference=" + mp.nstr(finite_difference, 16))
print("mixed exact=" + mp.nstr(exact_score, 16))
print("constant integral=" + mp.nstr(constant_integral, 16))
print("constant claim=" + mp.nstr(constant_claim, 16))
print("nonsymmetric integral=" + mp.nstr(nonsymmetric_integral, 16))
print("sign-free bound=" + mp.nstr(sign_free_claim, 16))
print("variable-direction integral=" + mp.nstr(variable_direction_integral, 16))
print("variable-direction bound=" + mp.nstr(variable_direction_bound, 16))
print("scaled Fisher integral=" + mp.nstr(fisher_scaled, 16))
print("scaled square-root claim=" + mp.nstr(fisher_claim, 16))
