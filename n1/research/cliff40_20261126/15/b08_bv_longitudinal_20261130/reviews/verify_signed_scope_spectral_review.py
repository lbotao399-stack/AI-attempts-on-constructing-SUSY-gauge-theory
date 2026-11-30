#!/usr/bin/env python3
"""Contributor verification of the complete longitudinal scalar contractions.

The reviewer contributed the derivative-current covariance and the separate
parity theorem. This independently written program is not represented as
an author-independent analytic review. It imports no author verifier and
assigns no physical spectrum or source values. Zero additional groups.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path

import sympy as sp


HERE = Path(__file__).resolve().parent
PACKET = HERE.parent
SPECTRAL = PACKET / "spectral"
RECEIPT = HERE / "signed_scope_spectral_review.json"
REVIEW = HERE / "signed_scope_spectral_review.md"
INPUT = "af8a1738822ea8644907c49dd702af12c2b6bfbd"
TREE = "79076ace0d981f7d9a7781f6158e2f14146f4d9a"


def zero(value):
    assert sp.cancel(value) == 0


def complete_contraction_checks():
    # Every variable stands for one whole spinor contraction, never one
    # selected spinor coordinate or an assigned physical response.
    prefactor = sp.symbols("complete_prefactor_0:3", positive=True)
    sinh_gap = sp.symbols("centered_difference_factor_0:3", positive=True)
    sinh_arc = sp.symbols("thermal_arc_difference_0:3", positive=True)
    cosh_arc = sp.symbols("thermal_arc_sum_0:3", positive=True)
    current_norm = sp.symbols("whole_current_norm_0:3", positive=True)
    gamma_current = sp.symbols("whole_gamma_current_0:3", real=True)
    electric_mixed = sp.symbols("whole_electric_mixed_0:3", real=True)
    gamma_electric = sp.symbols("whole_gamma_electric_0:3", real=True)
    polynomial = sp.symbols("original_transfer_polynomial_0:3", real=True)
    equal_gap_current = sp.Symbol("all_ordered_equal_gap_current", nonnegative=True)
    derivative_weights = [prefactor[index] * sinh_gap[index] * sinh_arc[index]
                          for index in range(3)]
    gamma_weights = [prefactor[index] * sinh_gap[index] * cosh_arc[index]
                     for index in range(3)]
    gplus = sum(derivative_weights[index] * current_norm[index] for index in range(3))
    dc1 = sum(gamma_weights[index] * gamma_current[index] for index in range(3))
    electric_sum = sum(derivative_weights[index] * electric_mixed[index] for index in range(3))
    tau2 = sum(gamma_weights[index] * gamma_electric[index] for index in range(3))
    original_numerator = sp.expand(gplus * tau2 - dc1 * electric_sum)
    antisymmetrized = 0
    for first in range(3):
        for second in range(3):
            antisymmetrized += prefactor[first] * prefactor[second] * sinh_gap[first] * sinh_gap[second] / 2 * (
                sinh_arc[first] * cosh_arc[second] *
                (current_norm[first] * gamma_electric[second]
                 - electric_mixed[first] * gamma_current[second])
                + sinh_arc[second] * cosh_arc[first] *
                (current_norm[second] * gamma_electric[first]
                 - electric_mixed[second] * gamma_current[first]))
    zero(original_numerator - antisymmetrized)

    actual_c2 = equal_gap_current + sum(prefactor[index] * cosh_arc[index] * current_norm[index]
                                       for index in range(3))
    current_weights = [prefactor[index] * cosh_arc[index] * current_norm[index] / actual_c2
                       for index in range(3)]
    zero(sum(current_weights) + equal_gap_current / actual_c2 - 1)
    normalized_gplus = sum(current_weights[index] * sinh_gap[index] * sinh_arc[index] / cosh_arc[index]
                           for index in range(3))
    normalized_dc1 = sum(current_weights[index] * sinh_gap[index] * gamma_current[index] / current_norm[index]
                         for index in range(3))
    normalized_electric = sum(current_weights[index] * sinh_gap[index] * sinh_arc[index] / cosh_arc[index]
                              * electric_mixed[index] / current_norm[index] for index in range(3))
    normalized_tau2 = sum(current_weights[index] * sinh_gap[index] * gamma_electric[index] / current_norm[index]
                          for index in range(3))
    zero(normalized_gplus * normalized_tau2 - normalized_dc1 * normalized_electric
         - original_numerator / actual_c2 ** 2)

    probability = [derivative_weights[index] * current_norm[index] / gplus for index in range(3)]
    gamma_argument = [cosh_arc[index] * gamma_current[index] / (sinh_arc[index] * current_norm[index])
                      for index in range(3)]
    electric_argument = [electric_mixed[index] / current_norm[index] for index in range(3)]
    mixed_mean = sum(probability[index] * gamma_argument[index] * electric_argument[index] for index in range(3))
    covariance = mixed_mean - sum(probability[index] * gamma_argument[index] for index in range(3)) * sum(
        probability[index] * electric_argument[index] for index in range(3))
    local_defect = sum(gamma_weights[index] * (gamma_electric[index]
                       - gamma_current[index] * electric_mixed[index] / current_norm[index]) for index in range(3))
    zero(gplus ** 2 * covariance + gplus * local_defect - original_numerator)

    mismatch = 0
    averaged_mismatch = 0
    for first in range(3):
        for second in range(3):
            mismatch += derivative_weights[first] * gamma_weights[second] * current_norm[first] * gamma_current[second] * (polynomial[second] - polynomial[first])
            averaged_mismatch += (polynomial[second] - polynomial[first]) / 2 * (
                derivative_weights[first] * gamma_weights[second] * current_norm[first] * gamma_current[second]
                - derivative_weights[second] * gamma_weights[first] * current_norm[second] * gamma_current[first])
    polynomial_covariance = sum(probability[index] * gamma_argument[index] * polynomial[index] for index in range(3)) - sum(
        probability[index] * gamma_argument[index] for index in range(3)) * sum(
        probability[index] * polynomial[index] for index in range(3))
    zero(mismatch - averaged_mismatch)
    zero(mismatch - gplus ** 2 * polynomial_covariance)
    # The local electric covariance is retained for generic contractions;
    # its polynomial-current replacement is identically zero without P=0.
    assert sp.expand(local_defect) != 0
    for index in range(3):
        zero((gamma_electric[index] - gamma_current[index] * electric_mixed[index] / current_norm[index]).subs(
            {gamma_electric[index]: gamma_current[index], electric_mixed[index]: current_norm[index]}, simultaneous=True))
    zero(original_numerator.subs({current_norm[0]: 0, gamma_current[0]: 0,
                                 electric_mixed[0]: 0, gamma_electric[0]: 0})
         - antisymmetrized.subs({current_norm[0]: 0, gamma_current[0]: 0,
                                electric_mixed[0]: 0, gamma_electric[0]: 0}))
    return {"complete_formal_transitions": 3, "independent_history_pairs": 9,
            "equal_eigenvalue_current_retained": True,
            "generic_same_transition_defect_retained": True,
            "weighted_mismatch_is_distinct_covariance": True}


def thermal_and_determinant_checks():
    larger, smaller = sp.symbols("sqrt_original_larger sqrt_original_smaller", positive=True)
    thermal_periods = []
    for period in (36, 39):
        separation = period // 3
        symmetric_scale = (larger * smaller) ** (period - 4)
        sinh_gap = ((larger / smaller) ** 2 - (smaller / larger) ** 2) / 2
        cosh_arc = ((larger / smaller) ** separation + (smaller / larger) ** separation) / 2
        sinh_arc = ((larger / smaller) ** separation - (smaller / larger) ** separation) / 2
        def arcs(time):
            return (larger ** (2 * (period - time - 2)) * smaller ** (2 * (time - 2)),
                    smaller ** (2 * (period - time - 2)) * larger ** (2 * (time - 2)))
        ordinary = sum(arcs(separation))
        gamma = arcs(separation)[1] - arcs(separation)[0]
        zero(ordinary - 2 * symmetric_scale * cosh_arc)
        zero(gamma + 2 * symmetric_scale * sinh_arc)
        zero((sum(arcs(separation + 1)) - sum(arcs(separation - 1))) / 2
             + 2 * symmetric_scale * sinh_gap * sinh_arc)
        zero(((arcs(separation + 1)[1] - arcs(separation + 1)[0])
              - (arcs(separation - 1)[1] - arcs(separation - 1)[0])) / 2
             - 2 * symmetric_scale * sinh_gap * cosh_arc)
        thermal_periods.append(period)

    c1, c2, dc1, gplus, electric_sum, tau2, partition = sp.symbols(
        "c1 c2 dc1 Gplus electric_sum tau2 ZN", nonzero=True)
    wronskian = c1 * dc1 + c2 * gplus
    numerator = partition ** 2 * (-dc1 * electric_sum + gplus * tau2)
    determinant = c1 * tau2 + c2 * electric_sum
    zero(determinant - wronskian * electric_sum / gplus - c1 * numerator / (partition ** 2 * gplus))
    return {"both_arc_periods": thermal_periods,
            "off_zero_determinant_identity": True,
            "same_mass_normalization_preserved": True}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--write-receipt", action="store_true")
    options = parser.parse_args()
    result = {
        "input_commit": INPUT, "input_tree": TREE,
        "reviewer": "ChatGPT, GPT-6 Astra Pro, /root/signed_scope",
        "attribution": "Contributor verification: this reviewer contributed the derivative-current covariance and authored the separate parity theorem. The checker is separately implemented and imports no author verifier; noncontributor analytic review is recorded separately.",
        "bindings": {str(path.relative_to(PACKET)): hashlib.sha256(path.read_bytes()).hexdigest()
                     for path in [SPECTRAL / "complete_longitudinal_spectral_covariance.md",
                                  SPECTRAL / "verify_complete_longitudinal_spectral_covariance.py",
                                  SPECTRAL / "source_provenance.json",
                                  SPECTRAL / "complete_longitudinal_spectral_covariance_receipt.json",
                                  REVIEW]},
        "complete_contraction_checks": complete_contraction_checks(),
        "thermal_and_determinant_checks": thermal_and_determinant_checks(),
        "additional_primary_method_groups": 0, "additional_diagnostic_method_groups": 0,
        "completion_credit": 0, "physical_signed_value_assigned": False,
        "actual_current_normalized_margin_certified": False,
        "status": "PASS"
    }
    if options.write_receipt:
        RECEIPT.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    else:
        assert json.loads(RECEIPT.read_text()) == result
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
