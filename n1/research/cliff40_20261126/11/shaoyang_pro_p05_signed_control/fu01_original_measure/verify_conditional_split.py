#!/usr/bin/env python3
"""New exact geometry and scale checks; no old Pfaffian replay."""
from fractions import Fraction as Q
from itertools import product
import json

def step(x, mu, n):
    y = list(x)
    y[mu] = (y[mu] + 1) % n
    return tuple(y)

def central_link(x, mu, single_slice=None):
    if mu == 0 or (single_slice is not None and x[0] != single_slice):
        return 1
    return -1 if sum(x[1:mu]) % 2 else 1

def plaquette_center(x, mu, nu, n, single_slice=None):
    return (central_link(x, mu, single_slice)
            * central_link(step(x, mu, n), nu, single_slice)
            * central_link(step(x, nu, n), mu, single_slice)
            * central_link(x, nu, single_slice))

# Small periods are complete integer geometry checks, not gauge integrals.
# Larger periods test every parity/seam pattern used in the analytic proof.
geometry = []
for n in (4, 6, 432, 486, 864):
    coords = list(range(n)) if n <= 6 else sorted({0, 1, 2, n-2, n-1})
    sites = list(product(coords, repeat=4))
    global_checks = slice_checks = 0
    for x in sites:
        for mu in range(4):
            for nu in range(mu+1, 4):
                expected = 1 if mu == 0 else -1
                assert plaquette_center(x, mu, nu, n) == expected
                global_checks += 1
                if mu > 0:
                    expected_slice = -1 if x[0] == 0 else 1
                    assert plaquette_center(x, mu, nu, n, 0) == expected_slice
                    slice_checks += 1
    geometry.append({
        "N": n, "global_plaquette_checks": global_checks,
        "single_slice_spatial_checks": slice_checks,
        "complete_sites": n <= 6,
        "large_period_scope": "parity and periodic-seam contexts only" if n > 6 else None,
        "global_action_reflection": "A -> 6*N^4 - A",
        "single_slice_max_action": 6*n**3,
        "exact_density_ratio_at_beta_4logN": "N^" + str(24*n**3),
    })

# Odd periods do not admit this periodic all-spatial-flux construction.
odd_failures = 0
for x in product(range(3), repeat=4):
    for mu in range(1, 4):
        for nu in range(mu+1, 4):
            if plaquette_center(x, mu, nu, 3) != -1:
                odd_failures += 1
assert odd_failures > 0

def quaternion(v):
    norm = sum(x*x for x in v)
    return ((1-norm)/(1+norm),) + tuple(2*x/(1+norm) for x in v)

def adjoint(q):
    a,b,c,d = q
    return (
        (a*a+b*b-c*c-d*d, 2*(b*c-a*d), 2*(b*d+a*c)),
        (2*(b*c+a*d), a*a-b*b+c*c-d*d, 2*(c*d-a*b)),
        (2*(b*d-a*c), 2*(c*d+a*b), a*a-b*b-c*c+d*d),
    )

adjoint_checks = 0
for v in product((Q(0),Q(1,2),Q(-2,3)), repeat=3):
    q = quaternion(v)
    assert sum(a*a for a in q) == 1
    assert adjoint(q) == adjoint(tuple(-a for a in q))
    adjoint_checks += 1

# Only re-use parameters of the already certified open set.
# This is new action-threshold/range arithmetic, not a replay of its inertia.
n = 432
volume = n**4
gamma = Q(9,10**14)
epsilon = gamma/32
eta = Q(3,20000)
eta_prime = eta + 4*epsilon
t0 = Q(9820671690445,10**17)
half_width = gamma/4
tmax = t0+half_width
umax = tmax + Q(49,volume)
assert epsilon == Q(9,3200000000000000)
assert 0 < t0-half_width < tmax < Q(1,5184)
# log N < N-1 gives a rigorous sufficient B08-window test here.
assert tmax < Q(3,25*(n-1))
low_spatial_fraction_of_3V = eta_prime**2/2
assert low_spatial_fraction_of_3V < Q(1,80000000)
assert 24*n**3 == 1934917632
negative_body_ratio = gamma/(2*(8+2*umax))
haar_per_link = epsilon**3/12
assert 0 < negative_body_ratio < 1
assert 0 < haar_per_link < 1

# The tail conversion is exact symbolic exponent bookkeeping:
# exp(-2 beta x), beta=4 log N -> N^(-8x).
for x in (Q(0),Q(1,2),Q(1),Q(3,2),Q(3*volume)):
    assert 2*4*x == 8*x

print(json.dumps({
    "status": "PASS",
    "arithmetic": "integers and exact rational numbers only",
    "new_center_geometry": geometry,
    "central_adjoint_invariance_checks": adjoint_checks,
    "negative_controls": {"odd_N3_failed_uniform_spatial_flips": odd_failures},
    "inherited_negative_open_set_new_arithmetic": {
        "N": n, "volume": volume,
        "low_spatial_fraction_of_3V": str(low_spatial_fraction_of_3V),
        "strict_threshold": "1/80000000",
        "density_ratio_exponent_at_beta4logN": 24*n**3,
        "low_negative_loss_bound":
            "exp(-beta*action_coeff)*body_ratio^(6V)*haar_per_link^(4V)",
        "action_coeff": str(3*volume*eta_prime**2),
        "body_ratio": str(negative_body_ratio),
        "haar_per_link": str(haar_per_link),
        "body_pairs": 6*volume,
        "links": 4*volume,
        "old_inertia_or_positive_box_replays": 0,
    },
    "scope": "New geometry, exact scaling and action-threshold checks. Analytic transfer and change-of-variables proofs supply actual-law statements. No numerical physical integral or thermodynamic claim."
}, indent=2))
