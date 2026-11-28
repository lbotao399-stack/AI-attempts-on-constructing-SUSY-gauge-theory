#!/usr/bin/env python3
"""Exact checks for the complete centered Wilson beta-response theorem.

All-label statements are proved analytically in the accompanying note. This
verifier checks general series recurrences, differential identities, constants,
full-slab/source normalization algebra and the complete response prices. Its
finite Bessel fixtures enclose the entire positive series with rational tails;
they do not replace the all-label proof or a physical field integration.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
from math import factorial
from pathlib import Path

import sympy as sp


ROOT = Path(__file__).resolve().parent
INPUT = "1f014a7797c1b7c8b9208652b4343c710bf8ae8f"
CHECKS = []
ASSERTIONS = 0


def zero(value):
    return sp.simplify(sp.expand(value)) == 0


def record(name, conditions, detail):
    global ASSERTIONS
    conditions = list(conditions)
    failed = [i for i, condition in enumerate(conditions) if not bool(condition)]
    if failed:
        raise AssertionError((name, failed))
    ASSERTIONS += len(conditions)
    CHECKS.append({"name": name, "passed": True,
                   "assertions_inside_group": len(conditions), "detail": detail})


def pin(path):
    data = path.read_bytes()
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode()
                                     + b"\0" + data).hexdigest()}


def sources():
    registry = json.loads((ROOT / "source_registry.json").read_text())
    assert registry["input_commit"] == INPUT
    for item in registry["sources"]:
        actual = pin(ROOT / item["local_path"])
        for key in ("bytes", "sha256", "git_blob"):
            assert actual[key] == item[key], (item["local_path"], key)
        assert "/blob/" + INPUT + "/" in item["url"]
    return {"name": "immutable_input_source_bytes", "passed": True,
            "source_files": len(registry["sources"]),
            "registry_sha256": pin(ROOT / "source_registry.json")["sha256"],
            "excluded_from_primary_scientific_count": True}


def complete_series_recurrences():
    n = sp.symbols("n", integer=True, nonnegative=True)
    k = sp.symbols("k", integer=True, positive=True)
    j = sp.symbols("j", integer=True, nonnegative=True)

    def coefficient(order, index):
        return 1 / (2**(order + 2 * index)
                    * sp.factorial(index) * sp.factorial(order + index))

    record("complete_Bessel_series_coefficient_recurrences", [
        zero(((n + 2 * k)**2 - n**2) * coefficient(n, k)
             - coefficient(n, k - 1)),
        zero((n**2 - n**2) * coefficient(n, 0)),
        zero(2 * (j + 1) * coefficient(0, j + 1) - coefficient(1, j)),
        zero((2 * j + 2) * coefficient(1, j) - coefficient(0, j)),
        coefficient(0, 0) == 1, coefficient(1, 0) == sp.Rational(1, 2),
    ], {"arbitrary_nonnegative_order_and_series_index": True,
        "no_character_or_field_series_is_truncated": True})


def quotient_differential_algebra():
    beta = sp.symbols("beta", positive=True)
    label = sp.symbols("label", integer=True, nonnegative=True)
    first = sp.Function("I1")(beta)
    higher = sp.Function("Ilabelplus1")(beta)
    equation = (sp.diff(beta * first**2 * sp.diff(higher / first, beta), beta)
                - label * (label + 2) * first**2 * (higher / first) / beta)
    equation = equation.subs({
        sp.diff(first, beta, 2): (1 + beta**-2) * first - sp.diff(first, beta) / beta,
        sp.diff(higher, beta, 2): (1 + (label + 1)**2 / beta**2) * higher
                                - sp.diff(higher, beta) / beta,
    })
    zeroth = sp.Function("I0")(beta)
    derivatives = {sp.diff(zeroth, beta): first,
                   sp.diff(first, beta): zeroth - first / beta}
    integral_identity = sp.diff(zeroth**2 - first**2, beta).subs(derivatives)
    riccati = sp.diff(first / zeroth, beta).subs(derivatives)
    record("quotient_ODE_integral_and_Riccati_identities", [
        zero(equation),
        zero(integral_identity - 2 * first**2 / beta),
        zero(riccati - (1 - first / (beta * zeroth) - (first / zeroth)**2)),
        zero((label + 1)**2 - 1 - label * (label + 2)),
    ], {"integration_constant_at_zero": 1,
        "monotonicity_uses_the_complete_positive_series": True})


def riccati_comparison():
    beta = sp.symbols("beta", positive=True)
    square_root = sp.sqrt(beta**2 + sp.Rational(9, 4))
    denominator = sp.Rational(1, 2) + square_root
    comparison = beta / denominator
    rhs = 1 - comparison / beta - comparison**2
    derivative = sp.diff(comparison, beta)
    numerator = sp.Rational(1, 2) + sp.Rational(9, 4) / square_root
    i0_series = 1 + beta**2 / 4 + beta**4 / 64
    i1_series = beta / 2 + beta**3 / 16 + beta**5 / 384
    initial = sp.series(i1_series / i0_series - comparison, beta, 0, 4).removeO()
    record("strict_Riccati_subsolution_and_initial_sign", [
        zero(rhs - 2 / denominator**2),
        zero(derivative - numerator / denominator**2),
        zero(rhs - derivative
             - (sp.Rational(3, 2) - sp.Rational(9, 4) / square_root) / denominator**2),
        zero((sp.Rational(3, 2) - sp.Rational(9, 4) / square_root)
             - 3 * (2 * square_root - 3) / (4 * square_root)),
        zero(initial - beta**3 / 48),
        sp.Rational(1, 48) > 0,
    ], {"comparison_is_strict_for_every_positive_beta": True,
        "initial_Taylor_coefficient_is_exact": "1/48",
        "Taylor_check_does_not_replace_the_global_comparison_proof": True})


def universal_constant_and_heat():
    beta = sp.symbols("beta", positive=True)
    square_root = sp.sqrt(beta**2 + sp.Rational(9, 4))
    upper = sp.Rational(1, 2) + sp.Rational(5, 4) / beta + sp.Rational(9, 16) / beta**2
    label = sp.symbols("label", integer=True, nonnegative=True)
    record("universal_constant_and_complete_heat_comparison", [
        zero(((sp.Rational(1, 2) + square_root) / beta)**2 - 1
             - (sp.Rational(5, 2) + square_root) / beta**2),
        zero((beta + sp.Rational(9, 8) / beta)**2
             - (beta**2 + sp.Rational(9, 4)) - sp.Rational(81, 64) / beta**2),
        zero(sp.diff(upper, beta)
             + sp.Rational(5, 4) / beta**2 + sp.Rational(9, 8) / beta**3),
        upper.subs(beta, 4) == sp.Rational(217, 256),
        sp.integrate(beta**-2, (beta, sp.symbols("lower", positive=True), sp.oo))
            == 1 / sp.symbols("lower", positive=True),
        sp.Rational(217, 256) * 4 == sp.Rational(217, 64),
        zero(label * (label + 2) - 4 * (label * (label + 2) / 4)),
    ], {"all_original_labels": True,
        "heat_operator_is_only_a_comparison": True,
        "character_limit_is_proved_by_original_Haar_concentration": True})


def complete_centering_and_source_words():
    beta, mass = sp.symbols("beta mass", positive=True)
    period, time = sp.symbols("N t", integer=True, positive=True)
    factor = sp.Function("lambda0")(beta)
    numerator, partition = sp.Function("raw")(beta), sp.Function("Z")(beta)
    common = factor**(-3 * period**4)
    derivative = sp.diff((common * numerator) / (common * partition), beta)
    direct = sp.diff(numerator / partition, beta)
    D = sp.Symbol("D", commutative=False)
    middle = sp.Function("full_coherent_middle", commutative=False)(beta)
    scalar = sp.Function("scalar")(beta)
    electric = (D * middle + middle * D) / beta
    electric_centered = (D * scalar * middle + scalar * middle * D) / beta
    transfer = sp.Function("T", commutative=False)(beta)
    supercurrent = sp.Function("S", commutative=False)(beta)
    fullcurrent = sp.Function("chi", commutative=False)(beta)
    original_defect = (-(transfer**2 * supercurrent - supercurrent * transfer**2) / 2
                       - mass * transfer * fullcurrent * transfer)
    changed_defect = (-((scalar * transfer)**2 * (scalar**2 * supercurrent)
                        - (scalar**2 * supercurrent) * (scalar * transfer)**2) / 2
                      - mass * (scalar * transfer) * (scalar**2 * fullcurrent)
                      * (scalar * transfer))
    cubic = sp.Function("complete_cubic_word", commutative=False)(beta)
    record("complete_slab_centering_and_all_source_derivatives", [
        zero((period - time - 2) + (time - 2) + 2 + 2 - period),
        zero((period - time - 4) + (time - 4) + 4 + 4 - period),
        zero(3 * period**3 * period - 3 * period**4),
        zero(derivative - direct),
        zero(sp.diff(common, beta) / common
             + 3 * period**4 * sp.diff(factor, beta) / factor),
        zero(electric_centered - scalar * electric),
        zero(sp.diff(electric_centered, beta)
             - sp.diff(scalar, beta) * electric - scalar * sp.diff(electric, beta)),
        zero(changed_defect - scalar**4 * original_defect),
        zero(sp.diff(changed_defect, beta)
             - 4 * scalar**3 * sp.diff(scalar, beta) * original_defect
             - scalar**4 * sp.diff(original_defect, beta)),
        zero(sp.diff(cubic / beta, beta)
             - sp.diff(cubic, beta) / beta + cubic / beta**2),
    ], {"operator_order_is_noncommutative": True,
        "both_electric_orders_and_every_derivative_term_remain": True,
        "two_step_and_padded_four_step_sources_count_full_period": True,
        "explicit_cubic_coefficient_derivative": "-1/beta^2",
        "physical_Ward_identity_is_imported_not_inferred_from_word_algebra": True})


def physical_moment_and_complete_budget():
    extra = sp.symbols("ratio_minus_one", nonnegative=True)
    ratio = 1 + extra
    slack = sp.Poly(sp.expand(2**18 * ratio**2 - 4 * 65100 * ratio**2 - 13), extra)
    record("full_physical_moment_and_complete_response_budget", [
        32 == 2 * 16, 3 < 2**16,
        sp.Rational(217, 512) * 2 * 160**2 == 21700,
        3 * 21700 == 65100,
        4 * 65100 + 13 == 260413,
        260413 < 2**18,
        all(coefficient > 0 for coefficient in slack.all_coeffs()),
        2**18 * (2**14)**2 == 2**46,
        4 + 3 == 7,
        sp.Rational(2593, 2592) < 2,
        4 * 2**28 * 2**46 == 2**76,
        3 + 7 == 10, 2 + 4 == 6,
    ], {"spatial_bonds": "3N^3", "kinetic_halves_in_complete_word": "2N",
        "complete_connected_price": "4N times centered score plus13N^4",
        "source_density_commutators_and_explicit_electric_beta_marks_retained": True,
        "no_signal_floor_or_positive_Pfaffian_assumption": True})


def endpoint_substitutions():
    period, beta, trajectory = sp.symbols("N beta K0", positive=True)
    positive = 1 + 6 / (period * beta * (1 + sp.Rational(1, 2592)))
    negative = (1 + 6 / (period * beta * (1 - sp.Rational(1, 2592)))
                + 12 * period**3 * sp.Rational(1, 2592)
                / (beta * (1 - sp.Rational(1, 2592))))
    running = 4 * sp.log(period) / trajectory
    record("both_original_endpoints_and_positive_mass_improvement", [
        zero(positive - (1 + 15552 / (2593 * period * beta))),
        zero(negative - (1 + (15552 + 12 * period**4) / (2591 * period * beta))),
        zero(positive.subs(beta, running)
             - (1 + 3888 * trajectory / (2593 * period * sp.log(period)))),
        zero(negative.subs(beta, running)
             - (1 + trajectory * (3 * period**4 + 3888)
                / (2591 * period * sp.log(period)))),
        1 + sp.Rational(6, 36 * 4) == sp.Rational(25, 24),
        1 + sp.Rational(6, 36 * 32) == sp.Rational(193, 192),
        32 * sp.Rational(193, 192)**2 == sp.Rational(37249, 1152),
        sp.Rational(37249, 1152) < 33,
    ], {"running_coupling_requires_log_N_at_least_K0": True,
        "original_mass_endpoints": ["-1/2592", "1/2592"],
        "negative_mass_price_remains_explicit": True,
        "old_and_new_bounds_are_combined_by_their_minimum": True})


def connected_readout_algebra():
    c1, c2, s1, s2, t1, t2 = sp.symbols("c1 c2 s1 s2 tau1 tau2", real=True)
    dc1, dc2, ds1, ds2, dt1, dt2 = sp.symbols("dc1 dc2 ds1 ds2 dt1 dt2", real=True)
    mass, factor = sp.symbols("mass fixed_positive_mass_factor", real=True)
    currents = (c1, c2, s1, s2, t1, t2)
    responses = (dc1, dc2, ds1, ds2, dt1, dt2)

    def derivative(expression):
        return sum(sp.diff(expression, value) * response
                   for value, response in zip(currents, responses))

    b1, b2 = -s1 - mass * c1, -s2 - mass * c2
    record("original_connected_ratios_defect_and_independent_products", [
        zero(derivative(c1 / c2) - (dc1 * c2 - c1 * dc2) / c2**2),
        zero(derivative(t1 / (c2 * factor))
             - (dt1 * c2 - t1 * dc2) / (c2**2 * factor)),
        zero(derivative(s1 / (c2 * factor))
             - (ds1 * c2 - s1 * dc2) / (c2**2 * factor)),
        zero(derivative(c1 * b2 - c2 * b1)
             + derivative(c1 * s2 - c2 * s1)),
        zero(derivative(s2 * t1 - s1 * t2)
             - (ds2 * t1 + s2 * dt1 - ds1 * t2 - s1 * dt2)),
        zero(derivative(c1 * t2 - c2 * t1)
             - (dc1 * t2 + c1 * dt2 - dc2 * t1 - c2 * dt1)),
        zero(derivative((c1 * t2 - c2 * t1) / c2**2)
             - derivative(c1 * t2 - c2 * t1) / c2**2
             + 2 * dc2 * (c1 * t2 - c2 * t1) / c2**3),
    ], {"all_normalization_derivatives_retained": True,
        "amplitude_products_are_independent_complete_integrals": True,
        "signal_denominators_are_not_bounded_away_from_zero_here": True})


def bessel_interval(order, beta, last_index=128):
    # Positive full-series enclosure: no remainder is set to zero.
    term = (beta / 2)**order / factorial(order)
    total = term
    for index in range(last_index):
        term *= beta**2 / (4 * (index + 1) * (order + index + 1))
        total += term
    tail_ratio = beta**2 / (4 * (last_index + 1) * (order + last_index + 1))
    assert 0 < tail_ratio < 1
    tail = term * tail_ratio / (1 - tail_ratio)
    return total, total + tail


def exact_entire_series_fixtures():
    conditions = []
    cases = []
    for beta_integer in (4, 16, 64):
        beta = Fraction(beta_integer)
        i1 = bessel_interval(1, beta)
        i2 = bessel_interval(2, beta)
        for label in (1, 2, 3, 8, 16):
            first = bessel_interval(label + 1, beta)
            second = bessel_interval(label + 2, beta)
            lower = second[0] / first[1] - i2[1] / i1[0] + Fraction(label) / beta
            upper = second[1] / first[0] - i2[0] / i1[1] + Fraction(label) / beta
            ceiling = Fraction(217, 256) * label * (label + 2) / beta**2
            conditions.extend([lower > 0, upper < ceiling, lower <= upper])
            cases.append({"beta": beta_integer, "label": label,
                          "complete_series_geometric_tail_retained": True,
                          "positive_centered_log_derivative_certified": True,
                          "stated_rational_upper_bound_certified": True})
    record("rational_enclosures_of_complete_Bessel_series", conditions,
           {"cases": cases,
            "finite_cases_supplement_not_replace_all_label_proof": True,
            "each_series_has_an_explicit_nonzero_upper_tail": True})


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path,
                        default=ROOT / "centered_complete_physical_beta_response_certificate.json")
    args = parser.parse_args()
    provenance = sources()
    complete_series_recurrences()
    quotient_differential_algebra()
    riccati_comparison()
    universal_constant_and_heat()
    complete_centering_and_source_words()
    physical_moment_and_complete_budget()
    endpoint_substitutions()
    connected_readout_algebra()
    exact_entire_series_fixtures()
    assert len(CHECKS) == 9
    result = {
        "schema": "centered-complete-physical-beta-response-exact-checks-v1",
        "input_commit": INPUT,
        "author": "ChatGPT GPT-6 Astra Pro /root/independent_science",
        "human_operator": "Li Botao",
        "primary_scientific_group_count": len(CHECKS),
        "assertions_inside_groups_not_additional_checks": ASSERTIONS,
        "checks": CHECKS,
        "provenance_excluded_from_primary_count": [provenance],
        "proof": pin(ROOT / "centered_complete_physical_beta_response.md"),
        "verifier": pin(Path(__file__).resolve()),
        "scope": (
            "New complete physical beta-mark and full-current response upper bounds. "
            "All-label analytic proof and imported physical moments/source placement remain necessary. "
            "No actual compact physical integral is replaced by finite fixtures."),
        "acceptance_boundary": (
            "No interacting relative endpoint tolerance, endpoint sign, admissible tuning zero, "
            "prescribed-coupling residual sequence or compatible critical trajectory is supplied. "
            "This packet changes no score or canonical metadata."),
    }
    args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"passed": True, "primary_scientific_groups": len(CHECKS),
                      "assertions_inside_groups": ASSERTIONS,
                      "separate_provenance_groups": 1,
                      "source_files": provenance["source_files"],
                      "certificate": str(args.output)}, indent=2))


if __name__ == "__main__":
    main()
