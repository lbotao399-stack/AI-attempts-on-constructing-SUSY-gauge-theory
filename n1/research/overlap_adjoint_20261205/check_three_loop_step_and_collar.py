#!/usr/bin/env python3
"""Exact algebra only for three_loop_step_and_collar_remainder.md.

This does not check a lattice loop integral, a uniform remainder, or a
milestone. The field/source problem is not replaced by this calculation.
"""

import json

import sympy as s


checks = []


def check(name, expression):
    assert s.simplify(expression) == 0, (name, s.factor(expression))
    checks.append(name)


u, t, z, beta = s.symbols("u t z beta", positive=True)
c0, c1, r2, r3, r4, shift = s.symbols("c0 c1 r2 r3 r4 shift")
pi = s.pi
den = 16 * pi**2

# u denotes g^2 inside this algebra checker. Coarsening time is positive.
flow = 12 * u**2 / den + 48 * u**3 / den**2 + 336 * u**4 / den**3
step = (
    u
    + 12 * t * u**2 / den
    + (48 * t + 144 * t**2) * u**3 / den**2
    + (336 * t + 1440 * t**2 + 1728 * t**3) * u**4 / den**3
)
defect = s.series(s.diff(step, t) - flow.subs(u, step), u, 0, 5).removeO().expand()
for degree in range(5):
    check(f"finite_step_differential_equation_degree_{degree}", defect.coeff(u, degree))
check("finite_step_initial_value", step.subs(t, 0) - u)

inverse_step = s.series(4 / step.subs(u, 4 * z), z, 0, 3).removeO()
inverse_claim = (
    1 / z
    - 3 * t / pi**2
    - 3 * t * z / pi**4
    - (21 * t + 18 * t**2) * z**2 / (4 * pi**6)
)
for degree in range(-1, 3):
    check(
        f"inverse_step_degree_{degree}",
        s.expand(inverse_step - inverse_claim).coeff(z, degree),
    )

# Chain rule for the inverse-coupling scheme change.
base = 3 / pi**2 + 3 / (pi**4 * beta) + 21 / (4 * pi**6 * beta**2)
changed = beta + c0 + c1 / beta
third_changed = 21 / (4 * pi**6) + 3 * c0 / pi**4 - 3 * c1 / pi**2
scheme_defect = s.diff(changed, beta) * base - (
    3 / pi**2 + 3 / (pi**4 * changed) + third_changed / changed**2
)
scheme_series = s.series(scheme_defect.subs(beta, 1 / z), z, 0, 3).removeO().expand()
for degree in range(3):
    check(f"scheme_chain_rule_degree_{degree}", scheme_series.coeff(z, degree))
check(
    "nsvz_three_loop_conversion",
    third_changed.subs({c0: 0, c1: 3 / (4 * pi**4)}) - 3 / pi**6,
)
kappa = s.symbols("kappa", real=True)
check(
    "exact_collar_shift_scheme_coefficient",
    third_changed.subs({c0: 2 * kappa, c1: 0})
    - 21 / (4 * pi**6)
    - 6 * kappa / pi**4,
)

primitive3 = pi**2 * beta / 3 - s.log(beta) / 3 + 1 / (4 * pi**2 * beta)
check(
    "three_loop_primitive_exact_residual",
    s.diff(primitive3, beta) * base
    - 1
    + 5 / (2 * pi**6 * beta**3)
    + 21 / (16 * pi**8 * beta**4),
)
primitive2 = pi**2 * beta / 3 - s.log(pi**2 * beta + 1) / 3
check(
    "two_loop_primitive_exact_integral",
    s.diff(primitive2, beta) * (3 / pi**2 + 3 / (pi**4 * beta)) - 1,
)
check(
    "two_loop_primitive_derivative",
    s.diff(primitive2, beta) - pi**4 * beta / (3 * (pi**2 * beta + 1)),
)
check("three_loop_tail_antiderivative", s.diff(-1 / (2 * beta**2), beta) - beta**-3)
check("two_loop_tail_antiderivative", s.diff(-1 / beta, beta) - beta**-2)
c, b = s.symbols("c b", positive=True)
check("discrete_cubic_tail_integral", s.integrate((b + c * t) ** -3, (t, 0, s.oo)) - 1 / (2 * c * b**2))
check("discrete_quadratic_tail_integral", s.integrate((b + c * t) ** -2, (t, 0, s.oo)) - 1 / (c * b))
check("donor_fixed_point_defect_factor", 1 / (1 - s.Rational(1, 4)) - s.Rational(4, 3))

# Rational constants in the conditional actual finite-step error bound.
check(
    "finite_step_polynomial_rate_margin",
    s.Rational(1, 3) + s.Rational(1, 54) + s.Rational(7, 3888)
    + s.Rational(1, 324) - s.Rational(1387, 3888),
)
assert s.Rational(1387, 3888) < s.Rational(1, 2)
check(
    "finite_step_actual_rate_margin",
    s.Rational(1, 3) + s.Rational(1, 27) + s.Rational(7, 972)
    + s.Rational(1, 16) - s.Rational(1711, 3888),
)
assert s.Rational(1711, 3888) < s.Rational(1, 2)
check(
    "finite_step_integrated_polynomial_residual",
    s.Rational(2, 27**2) + s.Rational(7, 27 * 972)
    + s.Rational(2, 9 * 27**2) + s.Rational(4, 81)
    + s.Rational(56, 972) - s.Rational(965, 8748),
)
assert s.Rational(965, 8748) < s.Rational(1, 8)
check(
    "finite_step_lipschitz_exponent",
    2 * (s.Rational(12, 3**4 * 2**2) + s.Rational(84, 3**6 * 2**3))
    - s.Rational(25, 243),
)
assert s.Rational(25, 243) < s.Rational(1, 8)
K = s.symbols("K", nonnegative=True)
check("finite_step_final_bound", s.Rational(8, 7) * (16 * K + s.Rational(1, 8)) - (128 * K + 1) / 7)
d = s.symbols("d")
check("finite_step_reciprocal_identity", 1 / (b-d) - 1/b - d/b**2 - d**2/(b**2*(b-d)))
check("finite_step_squared_reciprocal_identity", 1 / (b-d)**2 - 1/b**2 - (2*b*d-d**2)/(b**2*(b-d)**2))

# Exact finite jets: terms of higher order in a cannot affect these readings.
a = 2 - 2 * s.cos(t)
remainder = r2 * a**2 / 2 + r3 * a**3 / 6 + r4 * a**4 / 24
compensator = remainder + shift * a / 2
second = s.diff(compensator, t, 2).subs(t, 0)
fourth = s.diff(compensator, t, 4).subs(t, 0)
check("collar_second_jet", second - shift)
check("collar_fourth_jet", fourth - 12 * r2 + shift)
check("collar_coupling_retag_invariant", second + fourth - 12 * r2)
scaled = compensator.subs(t, z * t)
check(
    "six_plaquette_scaled_jet_invariant",
    6 * (s.diff(scaled, t, 4).subs(t, 0) + z**2 * s.diff(scaled, t, 2).subs(t, 0))
    - 72 * r2 * z**4,
)
quartic_removed = remainder - r2 * a**2 / 2
check(
    "six_plaquette_sixth_jet_after_exact_quartic_subtraction",
    6 * s.diff(quartic_removed, t, 6).subs(t, 0) - 720 * r3,
)
check("anisotropy_root_defect_factor", 1 / (1 - s.Rational(1, 2)) - 2)

print(json.dumps({"status": "passed", "exact_checks": len(checks), "scope": "coefficient and jet algebra only", "checks": checks}, indent=2))
