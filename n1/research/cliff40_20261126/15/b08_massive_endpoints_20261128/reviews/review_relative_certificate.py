#!/usr/bin/env python3
"""Independent exact corner/critical-point replay of the conditional ratio certificate.

All entries here are algebraic controls for the five already contracted
physical readouts. No physical lattice integral or field restriction occurs.
"""
import argparse
import hashlib
import itertools
import json
from pathlib import Path
import sympy as s


ROOT = Path(__file__).resolve().parent
parser = argparse.ArgumentParser()
parser.add_argument("--proof", type=Path, required=True)
args = parser.parse_args()
ratio = s.symbols("reference_ratio", real=True)
epsilon = s.Rational(1, 32)
lower_delta = s.Rational(3511, 9216)
lower_numerator = s.Rational(1655, 4608)
margin_half = s.Rational(1939, 9216)
margin_twice = s.Rational(535, 2304)
all_values = []
critical_count = 0
for mass_sign in (-1, 1):
    for corner in itertools.product((-epsilon, epsilon), repeat=5):
        first = -mass_sign*ratio + corner[0]
        second = -(1+ratio)/2 + corner[1]
        third = mass_sign*(1+ratio)/2 + corner[2]
        fourth = ratio + corner[3]
        fifth = -mass_sign + corner[4]
        determinant = s.expand(first*third-second)
        numerator = s.expand(mass_sign*(fifth*second-fourth*third))
        checks = [determinant-lower_delta, numerator-lower_numerator,
                  2*numerator-determinant-margin_half,
                  2*determinant-numerator-margin_twice]
        for polynomial in checks:
            points = [s.Rational(0), s.Rational(1, 3)]
            derivative = s.diff(polynomial, ratio)
            if derivative != 0:
                for critical in s.solve(derivative, ratio):
                    if critical.is_real and 0 < critical < s.Rational(1, 3):
                        points.append(critical)
                        critical_count += 1
            values = [s.factor(polynomial.subs(ratio, point)) for point in points]
            assert min(values) >= 0, (mass_sign, corner, polynomial, values)
            all_values.extend(values)

# The corner step is exact because the four expressions are multiaffine
# in each of the five error coordinates separately. Check that property.
errors = s.symbols("e0:5", real=True)
for mass_sign in (-1, 1):
    first = -mass_sign*ratio + errors[0]
    second = -(1+ratio)/2 + errors[1]
    third = mass_sign*(1+ratio)/2 + errors[2]
    fourth = ratio + errors[3]
    fifth = -mass_sign + errors[4]
    determinant = first*third-second
    numerator = mass_sign*(fifth*second-fourth*third)
    for polynomial in [determinant, numerator, 2*numerator-determinant,
                       2*determinant-numerator]:
        assert all(s.diff(polynomial, error, 2) == 0 for error in errors)

assert s.Rational(4, 9)-s.Rational(65, 1024) == lower_delta
assert s.Rational(4, 9)-s.Rational(131, 1536) == lower_numerator
assert s.Rational(4, 9)-2*s.Rational(131, 1536)-s.Rational(65, 1024) == margin_half
assert s.Rational(4, 9)-2*s.Rational(65, 1024)-s.Rational(131, 1536) == margin_twice

source = args.proof
receipt = {
    "reviewer": "ChatGPT, GPT-6 Astra Pro, /root/tuning_analysis",
    "author_reviewed": "ChatGPT, GPT-6 Astra Pro, /root",
    "human_operator": "Li Botao",
    "proof_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
    "root_certificate_algebra_accepted": True,
    "mass_signs": 2,
    "error_corners_per_sign": 32,
    "inequalities_per_corner": 4,
    "continuous_reference_ratio_interval": "[0,1/3]",
    "interior_stationary_points_checked": critical_count,
    "rational_values_checked": len(all_values),
    "minimum_surplus_over_claimed_margins": str(min(all_values)),
    "multiaffine_corner_reduction_checked": True,
    "counting": "Reviewer replay; not additional primary scientific checks",
    "limitation": "Imported reference theorem is authored by this reviewer and is not independently accepted by this review; independent_science reviews it separately.",
}
(ROOT / "relative_certificate_review_checks.json").write_text(json.dumps(receipt, indent=2) + "\n")
print(json.dumps(receipt, indent=2))
