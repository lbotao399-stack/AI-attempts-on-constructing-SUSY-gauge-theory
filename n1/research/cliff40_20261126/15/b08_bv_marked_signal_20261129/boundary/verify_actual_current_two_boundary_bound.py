#!/usr/bin/env python3
"""Exact algebra for the two original character-boundary relative forms.

No source coefficient is assigned and no physical Haar integral is
evaluated.  The complete-current logarithmic theorem is an immutable
input, applied at its original kinetic-centered full-current cut.
"""

from __future__ import annotations

import argparse
from hashlib import sha1, sha256
import json
from pathlib import Path

import sympy as sp

HERE = Path(__file__).resolve().parent
REPOSITORY = HERE.parents[5]
INPUT = "836b6f54e8a21c5478d0f681924a3e88bb29420b"
TREE = "ed039a5f4a882427ef795901318e3c2a57ae36ca"


def verify_inputs():
    manifest = json.loads((HERE / "source_provenance.json").read_text())
    assert manifest["input_commit"] == INPUT
    assert manifest["input_tree"] == TREE
    for row in manifest["inputs"]:
        raw = (REPOSITORY / row["repository_path"]).read_bytes()
        assert len(raw) == row["bytes"]
        assert sha256(raw).hexdigest() == row["sha256"]
        assert sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() == row["git_blob"]
    return len(manifest["inputs"])


def exact_boundary_form():
    cutoff = sp.Symbol("J", integer=True, positive=True)
    beta, first, second = sp.symbols("beta I_Jplus1 I_Jplus2", positive=True)
    # Both complete character convolution factors include dimension n+1.
    upper_eigenvalue = 2 * sp.exp(-beta) * second / beta
    lower_eigenvalue = 2 * sp.exp(-beta) * first / beta
    upper = sp.cancel(-sp.exp(-beta) * first / (cutoff + 2) / (beta * upper_eigenvalue))
    lower = sp.cancel(-sp.exp(-beta) * second / (cutoff + 1) / (beta * lower_eigenvalue))
    assert sp.simplify(upper + first / (2 * (cutoff + 2) * second)) == 0
    assert sp.simplify(lower + second / (2 * (cutoff + 1) * first)) == 0
    upper_color_square = sp.factor(upper**2 * (cutoff + 1) * (cutoff + 3) / 4)
    lower_color_square = sp.factor(lower**2 * cutoff * (cutoff + 2) / 4)
    assert sp.simplify(upper_color_square - first**2 * (cutoff + 1) * (cutoff + 3) / (16 * second**2 * (cutoff + 2)**2)) == 0
    assert sp.simplify(lower_color_square - second**2 * cutoff * (cutoff + 2) / (16 * first**2 * (cutoff + 1)**2)) == 0
    assert sp.expand((cutoff + 2)**2 - (cutoff + 1) * (cutoff + 3)) == 1
    assert sp.expand((cutoff + 1)**2 - cutoff * (cutoff + 2)) == 1
    # J <= 16 beta - 1 implies ratio < 33+2/beta <34 at beta>=4.
    assert sp.simplify(1 + 2 * ((16 * beta - 1) + 2) / beta - (33 + 2 / beta)) == 0
    assert sp.Rational(33) + sp.Rational(2, 4) < 34
    color_bound = sp.Rational(34**2, 16)
    assert color_bound == sp.Rational(289, 4)
    # Verify the gap for every n>=16 beta-2 and beta>=4 by a polynomial
    # with strictly positive constant and nonnegative remaining coefficients.
    beta_excess, label_excess = sp.symbols("beta_excess label_excess", nonnegative=True)
    label = 16 * beta - 2 + label_excess
    numerator = sp.expand(label * (label + 1) - 14 * beta * (beta + label))
    factorization = 2 * (beta - 1) * (9 * beta - 1) + label_excess * (18 * beta - 3) + label_excess**2
    assert sp.expand(numerator - factorization) == 0
    positive_polynomial = sp.Poly(numerator.subs(beta, 4 + beta_excess), beta_excess, label_excess)
    assert all(coefficient > 0 for coefficient in positive_polynomial.coeffs())
    assert positive_polynomial.eval({beta_excess: 0, label_excess: 0}) == 210
    relative_form = color_bound / 7
    actual_current = relative_form * sp.Rational(2**45, 3)
    assert relative_form == sp.Rational(289, 28)
    assert actual_current == sp.Rational(289 * 2**45, 84)
    # The two endpoint terms are both retained: 2(a²+b²)-(a+b)²=(a-b)².
    first_endpoint, second_endpoint = sp.symbols("first_endpoint second_endpoint", real=True)
    assert sp.expand(2 * (first_endpoint**2 + second_endpoint**2) - (first_endpoint + second_endpoint)**2 - (first_endpoint - second_endpoint)**2) == 0
    endpoint_bound = 4 * actual_current
    assert endpoint_bound == sp.Rational(289 * 2**45, 21)
    assert endpoint_bound / 4 == sp.Rational(289 * 2**43, 21)
    return {
        "original_generator": "T_j=-i sigma_j/2",
        "complete_color_casimir": "n(n+2)/4",
        "boundary_labels": ["J+1", "J"],
        "upper_relative_coefficient": str(upper),
        "lower_relative_coefficient": str(lower),
        "upper_complete_color_square": str(upper_color_square),
        "lower_complete_color_square": str(lower_color_square),
        "strict_inverse_bessel_ratio_upper": 34,
        "color_square_upper": str(color_bound),
        "kinetic_log_gap_lower": "7 beta",
        "universal_gap_positive_polynomial": str(positive_polynomial.as_expr()),
        "relative_form_coefficient_over_beta": str(relative_form),
        "actual_current_coefficient_over_beta": str(actual_current),
        "two_endpoint_loss": 4,
        "two_endpoint_coefficient_over_beta": str(endpoint_bound),
        "prescribed_family_coefficient_over_log_N": str(endpoint_bound / 4),
        "all_other_spatial_factors": "Complete K_J/K eigenvalue product, each exactly 1 for n<=J and 0 otherwise; modulus<=1. No restriction on input current labels.",
        "cross_term_scope": "Distinct boundary convolution labels only; source-weighted mixed center and cross-density products not canceled.",
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--write-certificate", action="store_true")
    args = parser.parse_args()
    checked = verify_inputs()
    result = exact_boundary_form()
    receipt = {
        "actual_ai": "ChatGPT, GPT-6 Astra Pro, /root",
        "human_operator": "Li Botao",
        "input_commit": INPUT,
        "input_tree": TREE,
        "primary_exact_method_groups": 1,
        "groups": [{"name": "complete_two_boundary_actual_current_relative_form", "passed": True, "checks": result}],
        "source_inputs_checked": checked,
        "sympy_version": sp.__version__,
        "proof_sha256": sha256((HERE / "actual_current_two_boundary_bound.md").read_bytes()).hexdigest(),
        "script_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
        "source_provenance_sha256": sha256((HERE / "source_provenance.json").read_bytes()).hexdigest(),
        "actual_c2_local_boundary_bound_certified": True,
        "complete_marked_error_relative_bound_certified": False,
        "physical_signed_centers_evaluated": 0,
        "physical_numerator_endpoints_certified": False,
        "physical_origin_exclusion_certified": False,
        "actual_c2_normalization_replaced": False,
        "new_completion_credit": 0,
    }
    certificate = HERE / "actual_current_two_boundary_bound_receipt.json"
    if args.write_certificate:
        certificate.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
    else:
        assert json.loads(certificate.read_text()) == receipt
    print(json.dumps({"passed": True, "primary_exact_method_groups": 1, "source_inputs_checked": checked, "actual_c2_local_boundary_bound_certified": True, "complete_marked_error_relative_bound_certified": False}, sort_keys=True))


if __name__ == "__main__":
    main()
