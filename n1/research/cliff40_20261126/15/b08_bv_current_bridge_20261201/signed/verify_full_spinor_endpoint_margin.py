#!/usr/bin/env python3
"""Exact algebra for the full-spinor numerator certificate.

All symbols below denote complete spinor contractions. This checker
does not expand physical spinor components, specify a physical spectrum,
evaluate a Haar integral, or certify the missing relative residual.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path

import sympy as sp


def run_checks():
    # Each entry represents a complete independent transfer transition.
    weights = sp.symbols("weight_0:3", positive=True)
    thermal = sp.symbols("thermal_0:3", positive=True)
    current = sp.symbols("current_square_0:3", real=True)
    gamma = sp.symbols("gamma_current_0:3", real=True)
    electric = sp.symbols("electric_current_0:3", real=True)
    gamma_electric = sp.symbols("gamma_electric_current_0:3", real=True)
    current_derivative = sum(w * a for w, a in zip(weights, current))
    gamma_derivative = sum(w * c * b for w, c, b in zip(weights, thermal, gamma))
    gamma_unbiased = sum(w * b for w, b in zip(weights, gamma))
    thermal_current = sum(w * c * a for w, c, a in zip(weights, thermal, current))
    thermal_square = sum(w * c**2 * a for w, c, a in zip(weights, thermal, current))
    tau_one = -sum(w * e for w, e in zip(weights, electric))
    tau_two = sum(w * c * e for w, c, e in zip(weights, thermal, gamma_electric))
    original_numerator = current_derivative * tau_two + gamma_derivative * tau_one
    positive_part = current_derivative * thermal_current - gamma_derivative * gamma_unbiased
    residual_plus = sum(
        w * (current_derivative * c * (2 * ge - b - a)
             - gamma_derivative * (2 * e - a - b))
        for w, c, a, b, e, ge in
        zip(weights, thermal, current, gamma, electric, gamma_electric)
    )
    residual_minus = sum(
        w * (current_derivative * c * (2 * ge - b + a)
             - gamma_derivative * (2 * e - a + b))
        for w, c, a, b, e, ge in
        zip(weights, thermal, current, gamma, electric, gamma_electric)
    )
    assert sp.expand(2 * original_numerator - positive_part - residual_plus) == 0
    assert sp.expand(2 * original_numerator + positive_part - residual_minus) == 0
    independent_pairs = sum(
        weights[i] * weights[j] * thermal[j]
        * (current[i] * current[j] - gamma[i] * gamma[j])
        for i in range(3) for j in range(3)
    )
    assert sp.expand(positive_part - independent_pairs) == 0
    # Keep off-diagonal histories: their omission changes the polynomial.
    matched_pairs_only = sum(
        weights[i]**2 * thermal[i] * (current[i]**2 - gamma[i]**2)
        for i in range(3)
    )
    assert sp.expand(positive_part - matched_pairs_only) != 0

    # Complete residual square; no eigenspinor or spin component is selected.
    electric_square, magnetic_square, real_mixed = sp.symbols(
        "electric_square magnetic_square real_mixed", real=True
    )
    gamma_electric_square, gamma_magnetic_square = sp.symbols(
        "gamma_electric_square gamma_magnetic_square", real=True
    )
    residual_square_expanded = (
        electric_square + magnetic_square - 2*real_mixed
        + electric_square + magnetic_square + 2*real_mixed
        - 2*(gamma_electric_square-gamma_magnetic_square)
    )
    assert sp.expand(residual_square_expanded - (
        2*electric_square+2*magnetic_square
        - 2*gamma_electric_square+2*gamma_magnetic_square
    )) == 0

    # Clifford involution is used before any contraction expansion.
    coefficient_square = sum(
        w * ((current_derivative**2 * c**2 + gamma_derivative**2) * a
             - 2 * current_derivative * gamma_derivative * c * b)
        for w, c, a, b in zip(weights, thermal, current, gamma)
    )
    assert sp.expand(
        coefficient_square
        - current_derivative * (current_derivative * thermal_square - gamma_derivative**2)
    ) == 0
    c2, time = sp.symbols("complete_c2 time", positive=True)
    bound_square = current_derivative * (
        current_derivative**2 + 2 * c2 * current_derivative / time - gamma_derivative**2
    )
    assert sp.expand(
        bound_square - coefficient_square
        - current_derivative**2 * (current_derivative + 2 * c2 / time - thermal_square)
    ) == 0

    # Full-readout strengthening in section3, with both signs of h.
    # H0=G+u and h-q=v with |v|<=u; the exact excess is G*u+h*v.
    G, h, u, v = sp.symbols("G h u v", real=True)
    assert sp.expand(G * (G + u) - h * (h - v) - (G**2 - h**2)) == G*u + h*v
    for sign in (-1, 1):
        abs_h, slope_margin, triangle_slack = sp.symbols(
            "abs_h slope_margin triangle_slack", nonnegative=True
        )
        # Minimize h*v on the interval [-u,u], then keep explicit slack.
        expression = (G*u + h*v).subs({G: abs_h+slope_margin,
                                      h: sign*abs_h,
                                      v: -sign*u+sign*triangle_slack})
        assert sp.expand(expression - slope_margin*u - abs_h*triangle_slack) == 0

    # Rational thermal arcs at admitted even and odd cutoffs.
    # All ratios/eigenvalues and weights are exact rationals.
    arc_records = []
    for N in (36, 39, 42, 45):
        t = N // 3
        for larger, smaller in ((sp.Rational(3, 4), sp.Rational(1, 2)),
                                 (sp.Rational(5, 6), sp.Rational(2, 3))):
            ratio = larger/smaller
            forward = larger**(N-t-2) * smaller**(t-2)
            reverse = smaller**(N-t-2) * larger**(t-2)
            sinh_energy = (ratio-1/ratio)/2
            coth_half = (forward+reverse)/(forward-reverse)
            paired_derivative = sinh_energy*(forward-reverse)
            complete_pair = forward+reverse
            moment_excess = paired_derivative*(coth_half**2-1)/complete_pair
            expected_excess = 2*sinh_energy/((ratio**t-ratio**(-t))/2)
            assert moment_excess == expected_excess
            assert 0 < moment_excess < sp.Rational(2,t)
            assert sp.expand(paired_derivative*coth_half - sinh_energy*(forward+reverse)) == 0
        arc_records.append({"N":N,"t":t,"both_arcs":True})

    # The preceding strict Wronskian is not sufficient for G>|h|.
    # This abstract full-contraction negative control is not a Wilson law.
    t = 12
    corr = gamma_corr = derivative = gamma_slope = sp.Rational(0)
    for ratio in (sp.Rational(3,2), sp.Rational(2)):
        sinh_energy = (ratio-1/ratio)/2
        cosh_half = (ratio**(t//2)+ratio**(-t//2))/2
        sinh_half = (ratio**(t//2)-ratio**(-t//2))/2
        corr += cosh_half
        gamma_corr -= sinh_half
        derivative += sinh_energy*sinh_half
        gamma_slope += sinh_energy*cosh_half
    wronskian = corr*derivative + gamma_corr*gamma_slope
    assert wronskian > 0
    assert gamma_slope > derivative > 0
    return {
        "status":"pass",
        "primary_exact_check_groups":5,
        "groups":[
            "both_complete_residual_identities_and_independent_history_products",
            "full_clifford_coefficient_norm_and_monotone_thermal_replacement",
            "full_readout_one_sided_strengthening_for_both_slope_signs",
            "both_thermal_arcs_at_even_and_odd_admitted_periods",
            "strict_wronskian_does_not_imply_the_endpoint_slope_hypothesis"
        ],
        "admitted_arc_records":arc_records,
        "physical_spinor_component_expansion":False,
        "physical_haar_integral_evaluated":False,
        "actual_relative_residual_established":False,
        "actual_endpoint_supplier_established":False,
        "completion_credit":"0"
    }


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--write-receipt", type=Path)
    args=parser.parse_args()
    result=run_checks()
    receipt={
        "verifier_sha256":hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "result":result
    }
    if args.write_receipt:
        args.write_receipt.write_text(json.dumps(receipt,indent=2,sort_keys=True)+"\n")
    print(json.dumps(receipt,indent=2,sort_keys=True))


if __name__=="__main__":
    main()
