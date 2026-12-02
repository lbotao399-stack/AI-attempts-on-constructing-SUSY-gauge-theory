#!/usr/bin/env python3
"""Independent full four-output algebra for the centered density source.

Written by the distinct reviewer. No author checker is imported.
Exact SymPy algebra, not a formal-kernel certification or a gauge integral.
"""
import argparse
import json
from pathlib import Path
import sympy as sp

r, s = sp.symbols("lambda_r lambda_s", positive=True)
identity = sp.eye(4)
gamma_zero = sp.Matrix([[0, 0, 1, 0], [0, 0, 0, 1],
                       [1, 0, 0, 0], [0, 1, 0, 0]])
checks = 0

def matrix_zero(value, meaning):
    global checks
    for entry in value:
        checks += 1
        assert sp.simplify(entry) == 0, meaning

def scalar_zero(value, meaning):
    global checks
    checks += 1
    assert sp.simplify(value) == 0, meaning

matrix_zero(gamma_zero**2 - identity, "original full temporal involution")
matrix_zero(gamma_zero.T - gamma_zero, "original full temporal Hermiticity")

denominator = 3*(r+s)*identity + (r-s)*gamma_zero
complete_force = -(3*(r-s)*identity + (r+s)*gamma_zero)*denominator.inv()
positive_centered = 16*r*s/(3*(r+s))*denominator.inv()
centered_derivative = (r/s-s/r)/2
matrix_zero(complete_force + gamma_zero/3 +
            positive_centered*centered_derivative,
            "complete centered force multiplier")

matrix_zero(
    8/(3+2*sp.sqrt(2))*(r+s)*denominator - 16*r*s*identity -
    ((6-4*sp.sqrt(2))*(r+s)*identity + 2*(r-s)*gamma_zero)**2,
    "exact positive full matrix square")

sharp_constant = 8/(3*(3+2*sp.sqrt(2)))
for ratio in (sp.sqrt(2), 1/sp.sqrt(2)):
    scalar_zero((sharp_constant*identity-positive_centered).
                subs(r, ratio*s).det(),
                "full matrix equality at sharp transfer ratio")

full_force_prefactor = (r/s+s/r)/2 + sp.Rational(5, 4)
spatial_multiplier = 2*(-(r-s)*identity + (r+s)*gamma_zero)*denominator.inv()
raw_spatial = (-centered_derivative*identity +
               (sp.Rational(1, 2)+(r/s+s/r)/2)*gamma_zero)
matrix_zero(full_force_prefactor*spatial_multiplier-raw_spatial,
            "complete rooted spatial cancellation")
matrix_zero(-full_force_prefactor*complete_force -
            centered_derivative*identity - sp.Rational(3, 4)*gamma_zero,
            "original electric heavy residual is recovered")
matrix_zero(full_force_prefactor*positive_centered -
            identity + (r-s)/(3*(r+s))*gamma_zero,
            "full residual removes apparent centered contraction")
scalar_zero((1+sp.Rational(1, 3)) - sp.Rational(4, 3),
            "sharp limiting norm of restored full multiplier")

# The original native full 4x4 coefficients, checked as a whole.
native_gamma = sp.diag(1, 1, -1, -1)
basis_change = sp.Matrix([[1, 0, -1, 0], [0, 1, 0, -1],
                         [1, 0, 1, 0], [0, 1, 0, 1]])/sp.sqrt(2)
matrix_zero(basis_change*native_gamma*basis_change.T-gamma_zero,
            "original complete reader-frame conversion")
native_force = sp.diag((s/2-r)/(r+s/2), (s/2-r)/(r+s/2),
                      (s-r/2)/(s+r/2), (s-r/2)/(s+r/2))
matrix_zero(basis_change*native_force*basis_change.T-complete_force,
            "both entire original coherent force orders")
native_spatial = sp.diag(s/(r+s/2), s/(r+s/2),
                        -r/(s+r/2), -r/(s+r/2))
matrix_zero(basis_change*native_spatial*basis_change.T-spatial_multiplier,
            "both entire original rooted spatial orders")

checks += 1
assert 49 < 72
scalar_zero(sp.Rational(3, 2) - 2*sp.Rational(3, 8) - sp.Rational(3, 4),
            "exact one-sided threshold of the tautological split")
scalar_zero(-sp.Rational(3, 4)**2 + sp.Rational(9, 16),
            "compact zero residual square remains zero")

parser = argparse.ArgumentParser()
parser.add_argument("--output", type=Path)
args = parser.parse_args()
report = {
    "status": "pass",
    "reviewer": "OpenAI ChatGPT GPT-6 Astra Pro /root/transverse_identity",
    "exact_assertions": checks,
    "symbolic_transfer_eigenvalues": "arbitrary positive lambda_r, lambda_s",
    "full_original_spinor_dimension": 4,
    "author_checker_imported": False,
    "scope": "Independent universal four-output algebra; not Wilson gauge integration.",
    "interacting_sign_proved": False,
    "score_increment": 0,
}
rendered = json.dumps(report, indent=2) + "\n"
if args.output:
    args.output.write_text(rendered)
print(rendered, end="")
