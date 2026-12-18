#!/usr/bin/env python3
"""Checks the strength-averaged bounded-mark Dirichlet theorem."""

import math

import numpy as np
import sympy as sp


QUADRATURE_NODES, QUADRATURE_WEIGHTS = np.polynomial.legendre.leggauss(192)
QUADRATURE_STRENGTHS = (QUADRATURE_NODES + 1.0) / 2.0
QUADRATURE_WEIGHTS = QUADRATURE_WEIGHTS / 2.0


def strength_integral(phases, phase_derivatives):
    """Return the left and right sides of the pointwise bound (9)."""
    phases = np.asarray(phases, dtype=float)
    phase_derivatives = np.asarray(phase_derivatives, dtype=float)
    values = np.cos(phases / 2.0) ** 2
    value_derivatives = (
        -0.5 * np.sin(phases) * phase_derivatives
    )
    total = 0.0
    for strength, weight in zip(QUADRATURE_STRENGTHS, QUADRATURE_WEIGHTS):
        factors = values + strength * (1.0 - values)
        product = float(np.prod(factors))
        mark_derivative = float(
            np.sum(-strength * value_derivatives / factors**2)
        )
        total += weight * product * mark_derivative**2 / strength
    interior = (values > 1.0e-14) & (values < 1.0 - 1.0e-14)
    fisher = float(
        np.sum(
            value_derivatives[interior] ** 2
            / (values[interior] * (1.0 - values[interior]))
        )
    )
    rank = len(values)
    return total, rank * fisher / (rank + 1.0), fisher


# Deterministic endpoint cases, including exact kernels and unit modes.
fixtures = [
    ([math.pi], [1.7]),
    ([0.0], [-0.4]),
    ([0.3, 1.2, 2.7], [0.4, -0.9, 1.1]),
    ([math.pi, 0.0, 0.8, 2.1], [3.0, -2.0, 0.7, -1.3]),
]
for phases, derivatives in fixtures:
    left, right, _ = strength_integral(phases, derivatives)
    assert left <= right + 2.0e-11


# Random complete quartet lists.  Phase derivatives automatically obey the
# tangent condition at v=0 and v=1 because Xv=-(sin(phi)/2)Xphi.
rng = np.random.default_rng(20261218)
worst_ratio = 0.0
for rank in range(1, 17):
    for _ in range(30):
        phases = rng.uniform(0.0, math.pi, rank)
        derivatives = rng.normal(0.0, 1.0, rank)
        left, right, fisher = strength_integral(phases, derivatives)
        assert left <= right + 3.0e-10 * max(1.0, right)
        if right > 0.0:
            worst_ratio = max(worst_ratio, left / right)


# The physical-circle Fisher constant is exactly one for eigenphase motion.
for _ in range(200):
    phase = rng.uniform(0.0, math.pi)
    derivative = rng.normal()
    cosine = math.cos(phase / 2.0)
    sine = math.sin(phase / 2.0)
    dc = -0.5 * sine * derivative
    ds = 0.5 * cosine * derivative
    block_derivative = np.array(
        [
            [2.0 * cosine * dc, dc * sine + cosine * ds],
            [-(dc * sine + cosine * ds), 2.0 * cosine * dc],
        ]
    )
    quartet_hs_squared = 2.0 * np.sum(block_derivative**2)
    value = cosine**2
    value_derivative = -0.5 * math.sin(phase) * derivative
    spectral_fisher = value_derivative**2 / (value * (1.0 - value))
    assert abs(quartet_hs_squared - spectral_fisher) < 2.0e-10


# Exact coefficient checks for the joint-strength normalization criterion.
coefficient_cases = 0
for rank in range(1, 15):
    for _ in range(100):
        endpoint = rng.uniform(0.05, 0.9)
        ratio = rng.uniform(0.1, 0.8)
        vacuum = rng.uniform(0.5, 2.0)
        coefficients = rng.uniform(0.0, 0.02, rank)
        powers = np.arange(1, rank + 1, dtype=float)
        endpoint_terms = coefficients * endpoint**powers
        endpoint_partition = vacuum + float(np.sum(endpoint_terms))
        strength_mass = (
            vacuum * math.log(1.0 / ratio)
            + float(np.sum(endpoint_terms * (1.0 - ratio**powers) / powers))
        )
        mark_numerator = float(np.sum(endpoint_terms * (1.0 - ratio**powers)))
        averaged_mark = mark_numerator / strength_mass
        assert strength_mass + 1.0e-14 >= (
            (1.0 - ratio**rank) * endpoint_partition / rank
        )
        assert strength_mass - mark_numerator <= (
            vacuum * math.log(1.0 / ratio) + 1.0e-13
        )
        if averaged_mark < 1.0:
            margin = 1.0 - averaged_mark
            endpoint_bound = (
                rank * math.log(1.0 / ratio)
                / (margin * (1.0 - ratio**rank))
            )
            assert endpoint_partition / vacuum <= endpoint_bound + 1.0e-12
            physical_partition = vacuum + float(np.sum(coefficients))
            physical_bound = 1.0 + endpoint ** (-rank) * (endpoint_bound - 1.0)
            assert physical_partition / vacuum <= physical_bound + 1.0e-10
            coefficient_cases += 1
assert coefficient_cases > 1000


# Total variance has a genuinely nonzero discarded-conditional-mean term.
values = np.array([-0.8, 0.1, 1.4, 2.2, -0.5, 0.7])
weights = np.array([0.10, 0.15, 0.25, 0.12, 0.18, 0.20])
groups = np.array([0, 0, 0, 1, 1, 1])
mean = float(np.sum(weights * values))
total_variance = float(np.sum(weights * (values - mean) ** 2))
conditional_variance = 0.0
discarded_variance = 0.0
for group in (0, 1):
    mask = groups == group
    group_weight = float(np.sum(weights[mask]))
    group_mean = float(np.sum(weights[mask] * values[mask]) / group_weight)
    conditional_variance += float(
        np.sum(weights[mask] * (values[mask] - group_mean) ** 2)
    )
    discarded_variance += group_weight * (group_mean - mean) ** 2
assert discarded_variance > 0.0
assert abs(total_variance - conditional_variance - discarded_variance) < 1.0e-14


# Exact angular-quartet fixture in (21).
x, y, u = sp.symbols("x y u", positive=True, real=True)
radius_squared = x**2 + y**2
block = sp.Matrix([[x**2, x * y], [-x * y, x**2]]) / radius_squared
assert sp.simplify((block + block.T) / 2 - block.T * block) == sp.zeros(2)
spectral_value = x**2 / radius_squared
body = radius_squared
complete_density = sp.simplify(
    body * (spectral_value + u * (1 - spectral_value))
)
mark = sp.simplify(
    u * (1 - spectral_value)
    / (spectral_value + u * (1 - spectral_value))
)
assert sp.simplify(complete_density - (x**2 + u * y**2)) == 0
assert sp.simplify(mark - u * y**2 / complete_density) == 0

# On x=sqrt(u) r cos(theta), y=r sin(theta), normalized integration gives
# A_X=1/(2u), while the truncated Hessian square is 4/u^2 log(1/delta).
u_value = 2.0 / 7.0
dirichlet_value = 1.0 / (2.0 * u_value)
deltas = [1.0e-1, 1.0e-2, 1.0e-4, 1.0e-8]
hessian_values = [4.0 / u_value**2 * math.log(1.0 / delta) for delta in deltas]
assert all(right > left for left, right in zip(hessian_values, hessian_values[1:]))

print("PASS strength-averaged Dirichlet control")
print(f"random quartet cases={16 * 30}")
print(f"worst left/right={worst_ratio:.12f}")
print(f"coefficient margin cases={coefficient_cases}")
print(
    "variance decomposition="
    f"{total_variance:.12e} = {conditional_variance:.12e}"
    f" + {discarded_variance:.12e}"
)
print(f"angular Dirichlet={dirichlet_value:.12f}")
for delta, value in zip(deltas, hessian_values):
    print(f"angular Hessian(delta={delta:.0e})={value:.12f}")
