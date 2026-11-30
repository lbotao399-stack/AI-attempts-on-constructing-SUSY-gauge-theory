#!/usr/bin/env python3
"""Read-only independent bindings and algebra for the local boundary review.

The author's scientific group is not counted again.  This review does
not evaluate physical signed centers or the complete marked error.
"""

from __future__ import annotations

from hashlib import sha1, sha256
import json
from pathlib import Path

import sympy as sp

HERE = Path(__file__).resolve().parent
PACKET = HERE.parent
REPOSITORY = HERE.parents[5]


def independent_algebra():
    imaginary = sp.I
    pauli = [sp.Matrix([[0, 1], [1, 0]]),
             sp.Matrix([[0, -imaginary], [imaginary, 0]]),
             sp.Matrix([[1, 0], [0, -1]])]
    generators = [-imaginary * matrix / 2 for matrix in pauli]
    assert sum((-matrix**2 for matrix in generators), sp.zeros(2)) == sp.eye(2) * sp.Rational(3, 4)
    # All weights k=0,...,n of the complete irreducible representation:
    # J3²+(J+J-+J-J+)/2, with both endpoint terms retained.
    label, weight = sp.symbols("label weight", integer=True)
    complete_casimir = (label - 2 * weight)**2 / 4 + (
        (weight + 1) * (label - weight) + weight * (label - weight + 1)) / 2
    assert sp.expand(complete_casimir - label * (label + 2) / 4) == 0

    beta = sp.Symbol("beta", positive=True)
    cutoff = sp.Symbol("J", integer=True, positive=True)
    first, second = sp.symbols("I_Jplus1 I_Jplus2", positive=True)
    boundary_data = [(cutoff + 1, first, second), (cutoff, second, first)]
    color_squares = []
    for boundary_label, boundary_bessel, eigenvalue_bessel in boundary_data:
        dimension = boundary_label + 1
        convolution_eigenvalue = 2 * sp.exp(-beta) * eigenvalue_bessel / beta
        coefficient = -sp.exp(-beta) * boundary_bessel / (dimension * beta * convolution_eigenvalue)
        assert sp.simplify(coefficient + boundary_bessel / (2 * dimension * eigenvalue_bessel)) == 0
        color_squares.append(sp.factor(coefficient**2 * boundary_label * (boundary_label + 2) / 4))
    assert sp.simplify(color_squares[0] / (first / second)**2
                       - sp.Rational(1, 16) * (1 - 1 / (cutoff + 2)**2)) == 0
    assert sp.simplify(color_squares[1] / (second / first)**2
                       - sp.Rational(1, 16) * (1 - 1 / (cutoff + 1)**2)) == 0
    assert sp.Rational(33) + sp.Rational(1, 2) < 34
    assert sp.Rational(34**2, 16) == sp.Rational(289, 4)

    # Independent gap check by monotonicity, rather than the author's
    # two-variable nonnegative-coefficient expansion.
    positive_label = sp.Symbol("positive_label", nonnegative=True)
    gap = positive_label * (positive_label + 1) / (2 * (beta + positive_label))
    assert sp.simplify(sp.diff(gap, positive_label)
                       - (positive_label**2 + 2 * beta * positive_label + beta)
                       / (2 * (beta + positive_label)**2)) == 0
    endpoint_gap = sp.factor(gap.subs(positive_label, 16 * beta - 2) - 7 * beta)
    assert sp.simplify(endpoint_gap - (beta - 1) * (9 * beta - 1) / (17 * beta - 2)) == 0
    assert endpoint_gap.subs(beta, 4) > 0

    # Complex endpoint terms retain their interference; no mixed term is
    # assigned zero in the factor-four step.
    ar, ai, br, bi = sp.symbols("ar ai br bi", real=True)
    first_endpoint, second_endpoint = ar + imaginary * ai, br + imaginary * bi
    identity = 2 * (sp.Abs(first_endpoint)**2 + sp.Abs(second_endpoint)**2)
    identity -= sp.Abs(first_endpoint + second_endpoint)**2 + sp.Abs(first_endpoint - second_endpoint)**2
    assert sp.expand(identity) == 0

    local = sp.Rational(289, 4) / 7
    normalized = local * sp.Rational(2**45, 3)
    endpoint = 4 * normalized
    assert local == sp.Rational(289, 28)
    assert normalized == sp.Rational(289 * 2**45, 84)
    assert endpoint == sp.Rational(289 * 2**45, 21)
    assert endpoint / 4 == sp.Rational(289 * 2**43, 21)
    return {
        "original_fundamental_casimir": "3/4",
        "complete_label_casimir": "n(n+2)/4",
        "both_boundary_coefficient_squares": [str(value) for value in color_squares],
        "independent_gap_monotonicity_check": True,
        "gap_at_smallest_allowed_label_minus_7beta": str(endpoint_gap),
        "complex_two_endpoint_interference_retained": True,
        "relative_form_coefficient": str(local),
        "actual_current_local_coefficient": str(normalized),
        "actual_current_two_endpoint_coefficient": str(endpoint),
        "additional_primary_method_groups": 0,
    }


def main():
    record = json.loads((HERE / "boundary_review.json").read_text())
    assert record["input_commit"] == "836b6f54e8a21c5478d0f681924a3e88bb29420b"
    assert record["input_tree"] == "ed039a5f4a882427ef795901318e3c2a57ae36ca"
    assert record["additional_primary_groups"] == 0 and record["new_completion_credit"] == 0
    assert record["reviewer"] == "ChatGPT, GPT-6 Astra Pro, /root/staple_tensor_extension"
    assert record["decision"] == "accept_stated_local_boundary_theorem"
    assert len(record["bindings"]) == 9
    author_rows = [row for row in record["bindings"] if "path" in row]
    source_rows = [row for row in record["bindings"] if "repository_path" in row]
    assert len(author_rows) == 4 and len(source_rows) == 5
    assert {row["path"] for row in author_rows} == {
        "boundary/actual_current_two_boundary_bound.md",
        "boundary/verify_actual_current_two_boundary_bound.py",
        "boundary/source_provenance.json",
        "boundary/actual_current_two_boundary_bound_receipt.json",
    }
    author_provenance = json.loads((PACKET / "boundary/source_provenance.json").read_text())
    assert source_rows == author_provenance["inputs"]
    for row in record["bindings"]:
        path = (REPOSITORY / row["repository_path"]) if "repository_path" in row else (PACKET / row["path"])
        data = path.read_bytes()
        assert len(data) == row["bytes"]
        assert sha256(data).hexdigest() == row["sha256"]
        assert sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest() == row["git_blob"]
    assert sha256((HERE / "boundary_review.md").read_bytes()).hexdigest() == record["review_document_sha256"]
    assert sha256(Path(__file__).read_bytes()).hexdigest() == record["review_verifier_sha256"]
    checks = independent_algebra()
    assert checks == record["independent_exact_checks"]
    author_receipt = json.loads((PACKET / "boundary/actual_current_two_boundary_bound_receipt.json").read_text())
    assert author_receipt["primary_exact_method_groups"] == 1
    assert author_receipt["source_inputs_checked"] == 5
    assert author_receipt["actual_c2_local_boundary_bound_certified"] is True
    assert author_receipt["complete_marked_error_relative_bound_certified"] is False
    print(json.dumps({"passed": True, "bound_author_files": 4,
                      "bound_original_source_blobs": 5,
                      "additional_primary_groups": 0,
                      "actual_c2_local_boundary_bound_accepted": True,
                      "complete_marked_error_relative_bound_certified": False,
                      "physical_origin_exclusion_certified": False}, sort_keys=True))


if __name__ == "__main__":
    main()
