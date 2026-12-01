"""Exact arithmetic for the PR73/PR71/PR80 composition audit.
This verifies only the displayed rational consequences, not the unproved
interacting estimates or the source theorems cited by the audit.
"""
from fractions import Fraction
import json
from pathlib import Path
import sympy as sp

base = Path(__file__).parent
b = sp.symbols("b", positive=True, integer=True)
m = sp.symbols("m", real=True)
mass_map = 2 * b * m / (2 + (b - 1) * m)
assert sp.simplify(
    3 * mass_map / (1 + mass_map)
    - 2 * (3 * b) * m / (2 + (3 * b - 1) * m)
) == 0
for tolerance, negative_denominator, positive_denominator in [
    (2592, 5185, 5183),
    (216, 433, 431),
]:
    lower = -sp.Rational(2) / (negative_denominator * b - 1)
    upper = sp.Rational(2) / (positive_denominator * b + 1)
    assert sp.simplify(mass_map.subs(m, lower) + sp.Rational(1, tolerance)) == 0
    assert sp.simplify(mass_map.subs(m, upper) - sp.Rational(1, tolerance)) == 0
assert sp.simplify(sp.diff(mass_map, m) - 4 * b / (2 + (b - 1) * m) ** 2) == 0

actual_sixth = Fraction(39747622863, 3379315417784390)
reference_slope = Fraction(2283437056, 200533921)
reference_intercept = Fraction(698096537, 2005339210)
mismatch_at_one = reference_slope + reference_intercept - actual_sixth
assert mismatch_at_one == Fraction(3965590897309056, 337931541778439)
assert reference_slope > 0 and mismatch_at_one > 0

profile_difference_slope = -Fraction(7104764066755, 841100226985984)
profile_difference_intercept = -Fraction(
    2745244749468437684880229, 10032110808596950000418684928
)
common_quadratic_difference = -Fraction(207, 7616)
assert profile_difference_slope < 0 and profile_difference_intercept < 0
assert profile_difference_slope / common_quadratic_difference > 0
assert profile_difference_intercept / common_quadratic_difference > 0

h_square_strict_lower = 3 * 432**2
assert h_square_strict_lower == 559872
gap_endpoint_mass = Fraction(1, 216)
compensator_norm_strict_lower = 6 * gap_endpoint_mass * h_square_strict_lower
assert compensator_norm_strict_lower == 15552
maximal_good_budget = Fraction(1, 27)
assert compensator_norm_strict_lower / maximal_good_budget == 419904
singleton_mass_allowance_strict_upper = Fraction(1, 162 * h_square_strict_lower)
assert singleton_mass_allowance_strict_upper == Fraction(1, 90699264)
assert 1 / (1 - gap_endpoint_mass) == Fraction(216, 215)

certificate = {
    "status": "PASS",
    "scope": "Exact displayed arithmetic only; no interacting closure claimed",
    "commits": {
        "PR73": "666f5a0dbfa2b79e97d8958f76fa791bce7504b5",
        "PR71": "3aae42f8deee92525c2a2a6a4c19f953234942a4",
        "PR80": "787fb8827a36e69d3ba0f25cefe5a3112d5ce82f",
        "canonical": "a573a6a4aab8412655530317e6e4fae2dac7e617",
    },
    "old_mass_endpoints": ["-2/(5185*b-1)", "2/(5183*b+1)"],
    "new_channel_test_endpoints": ["-2/(433*b-1)", "2/(431*b+1)"],
    "sixth_mismatch_at_damping_one": str(mismatch_at_one),
    "compensator_norm_strict_lower_at_gap_endpoint": str(compensator_norm_strict_lower),
    "ratio_to_maximal_good_budget_strict_lower": str(compensator_norm_strict_lower / maximal_good_budget),
    "singleton_mass_allowance_strict_upper": str(singleton_mass_allowance_strict_upper),
    "linear_source_constant_squared_at_actual_mass_lower_endpoint": "216/215",
}
destination = Path(__file__).with_name("composition_arithmetic_certificate.json")
destination.write_text(json.dumps(certificate, indent=2) + "\n")
print(json.dumps(certificate, indent=2))
