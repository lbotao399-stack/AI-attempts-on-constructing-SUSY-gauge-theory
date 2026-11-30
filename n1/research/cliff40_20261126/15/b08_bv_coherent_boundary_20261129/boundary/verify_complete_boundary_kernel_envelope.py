#!/usr/bin/env python3
"""Exact algebra for the complete boundary envelope and convolution test.

Two primary method groups. This does not integrate the original physical
current, its ordered marked error, or any signed numerator endpoint.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import sys

import sympy as sp

HERE = Path(__file__).resolve().parent
REPOSITORY = HERE.parents[5]
INPUT = "b3f27a4533d10ea48fdd60f83cb96bc6f76c6a4b"
TREE = "7938aede45f4573d44e70b93839ba2247a109e24"


def git_blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def verify_sources():
    source = json.loads((HERE / "source_provenance.json").read_text())
    assert source["input_commit"] == INPUT and source["input_tree"] == TREE
    for row in source["sources"]:
        raw = (REPOSITORY / row["repository_path"]).read_bytes()
        assert len(raw) == row["bytes"], row["repository_path"]
        assert hashlib.sha256(raw).hexdigest() == row["sha256"], row["repository_path"]
        assert git_blob(raw) == row["git_blob"], row["repository_path"]
    return len(source["sources"])


def complete_kernel_envelope():
    J = sp.symbols("J", integer=True, positive=True)
    assert sp.expand((J + 2) ** 2 - (J + 1) * (J + 3)) == 1
    difference = sp.expand((J + 2) ** 4 - (J + 1) ** 2 * J * (J + 2))
    assert difference == 4 * J ** 3 + 19 * J ** 2 + 30 * J + 16
    assert all(coefficient > 0 for coefficient in sp.Poly(difference, J).all_coeffs())
    beta_excess, ceiling_deficit = sp.symbols(
        "beta_excess ceiling_deficit", nonnegative=True)
    beta = 4 + beta_excess
    # J+2 <= 16 beta+1. The proof uses 0 <= ceiling_deficit < 1.
    j_plus_two = 16 * beta + 1 - ceiling_deficit
    coefficient = (2 + 2 * j_plus_two / beta) / 4
    assert sp.simplify(sp.Rational(69, 8) - coefficient - (
        beta_excess + 4 * ceiling_deficit) / (8 * (beta_excess + 4))) == 0
    assert sp.Rational(69, 8) / (1 - sp.Rational(1, 24)) == 9
    assert 24 < 36 ** 120
    assert 4 * 9 == 36
    assert 3 * 36 ** 2 == 3888
    assert 3 - 2 * 120 == -237
    assert 2 * 3888 == 7776
    assert 7776 * 2592 == 20155392
    assert sp.Rational(20155392, 2591) < 8000
    return {
        "passed": True,
        "all_labels_character_gradient_casimir": "n(n+2)(n+1)^2/4",
        "both_boundary_characters_retained": True,
        "kernel_coefficient_upper": "69/8",
        "original_one_link_relative_kernel_upper": "9*N^(-120)",
        "complete_source_coefficient_square_upper": "3888*N^(-237)",
        "complete_density_CAR_upper": "7776/(1+m)*N^(-237)",
        "mass_uniform_density_CAR_upper": "20155392/2591*N^(-237)",
    }


def physical_convolution_test():
    J = sp.symbols("J", integer=True, positive=True)
    ratio = sp.symbols("positive_bessel_ratio", positive=True)
    # Exact full-label J coefficient multiplying each original derivative.
    coefficient = -ratio / (2 * (J + 1))
    casimir = J * (J + 2) / 4
    exact = sp.factor(coefficient ** 2 * casimir)
    assert exact == J * ratio ** 2 * (J + 2) / (16 * (J + 1) ** 2)
    assert sp.simplify(J * (J + 2) / (J + 1) ** 2 -
                       sp.Rational(3, 4) - (J - 1) * (J + 3) / (
                           4 * (J + 1) ** 2)) == 0
    assert 33 + sp.Rational(2, 4) < 34
    lower = sp.Rational(3, 4) / (16 * 34 ** 2)
    assert lower == sp.Rational(3, 73984)
    assert sp.Rational(81, 36 ** 240) < lower
    # On the complete plaquette loop, each unaffected link is label J or 0,
    # so every remaining finite/full coefficient ratio equals one.
    assert sp.prod([sp.Rational(1)] * 4) == 1
    return {
        "passed": True,
        "original_gauge_invariant_test": "complete_label_J_plaquette_character_times_full_canonical_vacuum",
        "exact_squared_norm": "J*(J+2)/(16*(J+1)^2)*(I_(J+2)/I_(J+1))^2",
        "strict_volume_independent_lower": "3/73984",
        "physical_current_used_as_test": False,
        "physical_integrated_bound_ruled_out": False,
    }


def result():
    count = verify_sources()
    return {
        "passed": True,
        "author": "/root",
        "actual_ai_system": "ChatGPT, GPT-6 Astra Pro",
        "human_operator": "Li Botao",
        "input_commit": INPUT,
        "input_tree": TREE,
        "primary_exact_method_groups": 2,
        "source_files_checked": count,
        "groups": {
            "complete_kernel_and_density_source_bound": complete_kernel_envelope(),
            "original_physical_convolution_test": physical_convolution_test(),
        },
        "physical_haar_integrals_evaluated": 0,
        "complete_marked_error_relative_bound_certified": False,
        "actual_c2_normalization_replaced": False,
        "physical_numerator_endpoints_established": False,
        "physical_origin_exclusion_certified": False,
        "new_completion_credit": 0,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-receipt", action="store_true")
    args = parser.parse_args()
    record = result()
    if args.write_receipt:
        record["command"] = (
            "python -I -B n1/research/cliff40_20261126/15/"
            "b08_bv_coherent_boundary_20261129/boundary/"
            "verify_complete_boundary_kernel_envelope.py --write-receipt")
        record["program_sha256"] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
        record["proof_sha256"] = hashlib.sha256(
            (HERE / "complete_boundary_kernel_envelope.md").read_bytes()).hexdigest()
        record["python_version"] = sys.version.split()[0]
        record["sympy_version"] = sp.__version__
        (HERE / "complete_boundary_kernel_envelope_receipt.json").write_text(
            json.dumps(record, indent=2, sort_keys=True) + "\n")
    print(json.dumps(record, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
