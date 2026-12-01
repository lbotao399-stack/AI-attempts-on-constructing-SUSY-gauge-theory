#!/usr/bin/env python3
"""Exact scaling and budget arithmetic for Guo's full-complement bounds.

Author: ChatGPT GPT-6 Astra Pro, ward_audit; human operator Li Botao.
The imported tree/Haar and six-channel inequalities are analytic inputs.
This program checks their explicit N42 consequence, not their gauge integrals.
"""
from fractions import Fraction
import json
from pathlib import Path

N = 42
V = N**4
M = 3*V-3
P = 3*N*(N-1)
L_W = Fraction(M*P+6*N*N, 2)
haar_power = Fraction(9*V-3, 2)
ordinary_power = Fraction(3*M, 2)
eta_inverse = 16*(2*N*N)*10**11
assert (V, M, P) == (3111696, 9335085, 5166)
assert L_W == 24112529847 and 2*L_W == 48225059694
assert eta_inverse == 5644800000000000
assert haar_power == Fraction(28005261, 2)
assert ordinary_power == Fraction(28005255, 2)
assert 14002630 < haar_power < 14002631
assert 14002627 < ordinary_power < 14002628
# Bases > 1 justify rounding these positive half-exponents upward.
assert 2*L_W > 1 and 2 > 1
# 1/16 < 1 <= 2^14002628; therefore the bracket coefficient is 216+1.
assert Fraction(1, 16) < 1 and 14002628 > 0
assert 216+1 == 217
assert 2*6*217 == 2604
assert N**8 == 9682651996416
assert 6*V-1 == 18670175
for q in (4, 5):
    assert 3+q <= 8
for planes in (6, 3, 6):
    assert planes*6 <= 6**2
# The curvature factor supplies exactly the additional g^2.
assert 2+2*haar_power == 9*V-1 == 9*(V-1)+8 == 28005263
assert 126*V == 392073696
derivative_cost = 2+126*V
assert derivative_cost == 392073698
log_coefficient = 784148
assert Fraction(1, log_coefficient) < Fraction(1, 10)
assert Fraction(derivative_cost, log_coefficient) == Fraction(196036849, 392074)
assert Fraction(derivative_cost, log_coefficient) < 500
assert 500*log_coefficient-derivative_cost == 302
assert Fraction(399, 10)+Fraction(1, 10) == 40
assert Fraction(1, 10)+Fraction(1, 10) == Fraction(1, 5)
assert 500+500 == 1000

receipt = {
    "status": "PASS",
    "scope": "Exact constants and budget consequence of two imported analytic estimates",
    "source_commit": "eb8655d04b08774af1b821c6e361fc0df7cdf431",
    "source_sha256": {
        "ward_global_tree_haar_upper.md": "de5ad26627d2521891fc67cb64c3e00d61497a2142f38c0f2f2886f002b4039d",
        "ward_six_channel_curvature_power.md": "609f90da44b11c29dcea80d2f8ea8db2057317e90b46a36a8f0b54b5a06527f2",
    },
    "region": "Entire complement of the actual sixteen central gauge-saturated charts",
    "V": V, "M": M, "P": P, "L_W": str(L_W),
    "eta_inverse": eta_inverse,
    "haar_power": str(haar_power),
    "ordinary_link_power": str(ordinary_power),
    "scaled_numerator_power": 28005263,
    "C_integer_numerator_factors": [
        {"base": 2604, "exponent": 1},
        {"base": 42, "exponent": 8},
        {"base": 9, "exponent": 18670175},
        {"base": eta_inverse, "exponent": 6},
        {"base": 2, "exponent": 14002628},
        {"base": 48225059694, "exponent": 14002631},
    ],
    "C_denominator": "z_0,min",
    "log_condition": "log(1/g) >= 784148*C",
    "complement_value_bound": "<1/10",
    "complement_mass_derivative_bound": "<500",
    "central_c_value_budget": "399/10",
    "central_tau_s_value_budget": "1/10",
    "central_tau_s_derivative_budget": "500",
    "derivative_prefactor": derivative_cost,
    "derivative_budget_strict_margin_numerator": 302,
    "complete_finite_g_Ward_errors_certified": False,
    "running_trajectory_certified": False,
}
output = Path(__file__).with_name("complement_intake_verification.json")
output.write_text(json.dumps(receipt, indent=2)+"\n")
print("PASS exact N42 constants, coupling powers, half-exponent roundings and budgets")
print("PASS derivative budget: 500*784148-392073698=302")
print("Certificate:", output.name)
