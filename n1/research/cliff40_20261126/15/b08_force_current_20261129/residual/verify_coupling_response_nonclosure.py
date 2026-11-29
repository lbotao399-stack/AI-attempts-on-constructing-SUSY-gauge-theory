#!/usr/bin/env python3
"""Exact coefficient diagnostic only; no physical integral or bound is tested."""

import argparse
import hashlib
import json
from pathlib import Path

import sympy as sp


HERE = Path(__file__).resolve().parent
INPUT_HEAD = "673c63e3422c158c5b1def06541a77e08d8e5579"
INPUT_TREE = "d20727d58ed1eeb38ec66d001dd252f1268a8dfb"


def check_equal(left, right):
    assert sp.expand(left - right) == 0, (left, right)


def run_checks():
    # Each symbol below is an independent, completely integrated amplitude.
    # Algebraic symbols in this checker do not define replacement field sources.
    coefficient, coefficient_response = sp.symbols("coefficient coefficient_response")
    linked, full, magnetic = sp.symbols("linked full magnetic")
    inserted_linked, inserted_full, inserted_magnetic = sp.symbols(
        "inserted_linked inserted_full inserted_magnetic"
    )
    gradient_cross = sp.symbols("gradient_cross")

    # The inherited source Laplacian and the Laplacian of the magnetic product.
    laplacian = -sp.Rational(15, 2) * linked + sp.Rational(3, 2) * (
        full - coefficient * magnetic
    )
    laplacian_magnetic = -6 * magnetic
    inserted_laplacian = -sp.Rational(15, 2) * inserted_linked + sp.Rational(3, 2) * (
        inserted_full - coefficient * inserted_magnetic
    )

    # Weighted Haar product rule:
    # integral[V * gradient(source) * gradient(action)]
    # = integral[V * laplacian(source)] + integral[gradient(V)*gradient(source)].
    force_response = (
        -(inserted_laplacian + gradient_cross)
        + gradient_cross
        - coefficient_response * laplacian_magnetic
    )
    check_equal(
        force_response,
        sp.Rational(15, 2) * inserted_linked
        - sp.Rational(3, 2) * inserted_full
        + sp.Rational(3, 2) * coefficient * inserted_magnetic
        + 6 * coefficient_response * magnetic,
    )

    residual = laplacian + sp.Rational(3, 2) * coefficient * magnetic - sp.Rational(3, 2) * full
    check_equal(residual, -sp.Rational(15, 2) * linked)
    residual_response = (
        force_response
        + sp.Rational(3, 2) * coefficient_response * magnetic
        - sp.Rational(3, 2) * coefficient * inserted_magnetic
        + sp.Rational(3, 2) * inserted_full
    )
    linked_response = -inserted_linked - coefficient_response * magnetic
    check_equal(residual_response, -sp.Rational(15, 2) * linked_response)

    # At fixed physical Bessel coefficient, an arbitrary chosen-plaquette
    # anisotropy gives the same calculation with zero explicit source response.
    check_equal(
        residual_response.subs(coefficient_response, 0),
        sp.Rational(15, 2) * inserted_linked,
    )

    # Normalization uses the actual complete-current integral. Products of
    # raw amplitudes remain products of independent complete integrations.
    full_response = -inserted_full
    normalized_response = (residual_response * full - residual * full_response) / full**2
    normalized_linked_response = (linked_response * full - linked * full_response) / full**2
    check_equal(normalized_response, -sp.Rational(15, 2) * normalized_linked_response)
    check_equal(
        normalized_linked_response,
        -(inserted_linked * full - linked * inserted_full) / full**2
        - coefficient_response * magnetic / full,
    )

    # The two placements stay independent until their original half-average.
    # These are ordered-word labels: no odd field is exchanged with another.
    source_at_t, current_at_0, current_at_t, source_at_0 = sp.symbols(
        "source_at_t current_at_0 current_at_t source_at_0", commutative=False
    )
    magnetic_at_t, magnetic_at_0 = sp.symbols("magnetic_at_t magnetic_at_0", commutative=False)
    original_words = (source_at_t * current_at_0, current_at_t * source_at_0)
    differentiated_words = (
        -coefficient_response * magnetic_at_t * current_at_0,
        -coefficient_response * current_at_t * magnetic_at_0,
    )
    assert tuple(word.args for word in original_words) == (
        (source_at_t, current_at_0), (current_at_t, source_at_0)
    )
    check_equal(
        sum(differentiated_words) / 2,
        -coefficient_response * (
            magnetic_at_t * current_at_0 + current_at_t * magnetic_at_0
        ) / 2,
    )
    second_linked, second_magnetic, second_inserted_linked = sp.symbols(
        "second_linked second_magnetic second_inserted_linked"
    )
    second_linked_response = -second_inserted_linked - coefficient_response * second_magnetic
    check_equal(
        (residual_response - sp.Rational(15, 2) * second_linked_response) / 2,
        -sp.Rational(15, 2) * (linked_response + second_linked_response) / 2,
    )

    # Exact scalar Bessel derivative; no numerical approximation is used.
    beta, bessel_one, bessel_two = sp.symbols("beta bessel_one bessel_two", nonzero=True)
    bessel_one_response = bessel_two + bessel_one / beta
    bessel_two_response = bessel_one - 2 * bessel_two / beta
    ratio_response = (
        bessel_two_response * bessel_one - bessel_two * bessel_one_response
    ) / bessel_one**2
    check_equal(
        ratio_response,
        1 - 3 * bessel_two / (beta * bessel_one) - (bessel_two / bessel_one)**2,
    )

    return {
        "exact_coefficient_product_rule_group": "passed",
        "checked_variants": [
            "full beta response with the complete force density",
            "weighted Haar product rule cancels the explicit gradient cross term",
            "magnetic/full-current coefficients cancel to the linked response",
            "local gauge anisotropy at fixed original source coefficient",
            "normalization against the complete-current raw integral",
            "both original odd source placements before their half-average",
            "Bessel ratio derivative from the two exact recurrences",
        ],
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=HERE / "coupling_response_nonclosure_checks.json")
    args = parser.parse_args()
    proof = HERE / "coupling_response_nonclosure_diagnostic.md"
    report = {
        "diagnostic_only": True,
        "author": "ChatGPT, GPT-6 Astra Pro, /root/ward_same_mass_residual",
        "scientific_input_head": INPUT_HEAD,
        "scientific_input_tree": INPUT_TREE,
        "exact_check_groups": 1,
        "result": run_checks(),
        "proof_sha256": hashlib.sha256(proof.read_bytes()).hexdigest(),
        "checker_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "physical_integral_evaluated": False,
        "pointwise_relative_bound_proved": False,
        "same_mass_tuning_proved": False,
        "new_scored_leaf": None,
        "score_unchanged": "1011/25 = 40.44",
    }
    args.output.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print("PASS: 1 exact coefficient/product-rule diagnostic group; no physical bound claimed.")


if __name__ == "__main__":
    main()
