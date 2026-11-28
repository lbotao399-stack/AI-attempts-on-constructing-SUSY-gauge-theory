#!/usr/bin/env python3
"""Exact finite checks for the original electric residual note.

The scalar spectral fixtures are algebraic fixtures, not Wilson integrals.
No checked fixture supplies the missing interacting quantitative margin.
"""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path

import sympy as s


ROOT = Path(__file__).resolve().parent
PROOF = ROOT / "original_electric_residual_conditioning.md"
REGISTRY = ROOT / "source_registry.json"
CERTIFICATE = ROOT / "original_electric_residual_certificate.json"
INPUT = "f368a97fba6afa57ba472e898fe71144a4a1aa5d"


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify() -> dict:
    checks = []

    def record(name: str, condition: bool, scope: str) -> None:
        if not condition:
            raise AssertionError(name)
        checks.append({"name": name, "scope": scope, "passed": True})

    c1, c2, t1, t2, s1, s2, a0 = s.symbols("c1 c2 t1 t2 s1 s2 a0", real=True)
    delta = c1*t2-c2*t1
    wronskian = c1*(s2+2*t2)-c2*(s1+2*t1)
    residual1, residual2 = s1+a0*t1, s2+a0*t2
    record(
        "complete_original_readout_residual_identity",
        s.expand((2-a0)*delta-wronskian+c1*residual2-c2*residual1) == 0,
        "Symbolic identity for the six complete original integrated readouts; no source term is selected.",
    )

    numerator = s2*t1-s1*t2
    mixing_numerator = s1*c2-s2*c1
    record(
        "both_original_quotient_residual_numerators",
        s.expand(numerator-residual2*t1+residual1*t2) == 0
        and s.expand(mixing_numerator-a0*delta-residual1*c2+residual2*c1) == 0,
        "Exact original mass and mixing numerator identities, before division by the determinant.",
    )

    c1p, c2p, t1p, t2p, s1p, s2p, a0p = s.symbols(
        "c1p c2p t1p t2p s1p s2p a0p", real=True
    )
    values = (c1, c2, t1, t2, s1, s2, a0)
    derivatives = (c1p, c2p, t1p, t2p, s1p, s2p, a0p)

    def derivative(expr):
        return s.expand(sum(s.diff(expr, x)*xp for x, xp in zip(values, derivatives)))

    delta_p = derivative(delta)
    numerator_p = derivative(numerator)
    full_residual_derivative = derivative(residual2)*t1 + residual2*t1p - derivative(residual1)*t2 - residual1*t2p
    mass_right = t1*(s2p+a0*t2p)-t2*(s1p+a0*t1p)+residual2*t1p-residual1*t2p
    record(
        "full_mass_first_response_and_mixing_derivative_cancellation",
        s.expand(full_residual_derivative-numerator_p) == 0
        and s.diff(full_residual_derivative, a0p) == 0
        and s.expand(mass_right-numerator_p) == 0,
        "The complete differentiated original mass numerator includes all readout derivatives; a chosen mixing derivative cancels exactly.",
    )

    mixing_right = c2*(s1p+a0*t1p)-c1*(s2p+a0*t2p)+residual1*c2p-residual2*c1p+a0*delta_p
    full_mixing_derivative = derivative(a0*delta+residual1*c2-residual2*c1)
    record(
        "full_mixing_first_response_and_mixing_derivative_cancellation",
        s.expand(mixing_right-derivative(mixing_numerator)) == 0
        and s.expand(full_mixing_derivative-derivative(mixing_numerator)) == 0
        and s.diff(full_mixing_derivative, a0p) == 0,
        "Exact numerator identity underlying the original current-mixing response, including every normalization-dependent derivative.",
    )

    period = s.symbols("N", positive=True, integer=True)
    h = period/6
    even = s.cancel(2*h/(h*h))
    odd = s.cancel(2*h/(h*h-s.Rational(1, 4)))
    record(
        "parity_exact_electric_constants",
        s.cancel(even-12/period) == 0 and s.cancel(odd-12*period/(period**2-9)) == 0,
        "Exact substitution of the even and odd thermal midpoint offsets into 2h/(h²−d²).",
    )

    hsym, dsym, energy = s.symbols("h d E", real=True)
    top = s.sinh(energy)*s.sinh(hsym*energy)
    bottom = s.cosh(hsym*energy)-s.cosh(dsym*energy)
    record(
        "sharp_small_energy_constant",
        top.subs(energy, 0) == 0 and bottom.subs(energy, 0) == 0
        and s.diff(top, energy).subs(energy, 0) == 0
        and s.diff(bottom, energy).subs(energy, 0) == 0
        and s.cancel(s.diff(top, energy, 2).subs(energy, 0)/s.diff(bottom, energy, 2).subs(energy, 0)-2*hsym/(hsym**2-dsym**2)) == 0,
        "The nonzero quadratic Taylor coefficients give the sharp scalar limit for h>d≥0; no asymptotic Wilson claim.",
    )

    def hyperbolic_cosine(q, power):
        return (q**power+q**(-power))/2

    def hyperbolic_sine(q, power):
        return (q**power-q**(-power))/2

    periods = (36, 39, 72, 75)
    # E=2 log(q): all powers below are integers, including the odd midpoint.
    weighted_energies = ((s.Integer(1), s.Integer(3)),
                         (s.Rational(3, 2), s.Rational(5, 3)),
                         (s.Integer(2), s.Rational(7, 4)),
                         (s.Rational(5, 2), s.Rational(11, 5)))
    scalar_ok, centered_ok = True, True
    for n in periods:
        hpower = n//3
        dpower = n % 2
        coefficient = s.Rational(12, n) if dpower == 0 else s.Rational(12*n, n*n-9)
        current = sum(weight*hyperbolic_cosine(q, hpower) for q, weight in weighted_energies)
        midpoint = sum(weight*hyperbolic_cosine(q, dpower) for q, weight in weighted_energies)
        negative_difference = sum(weight*hyperbolic_sine(q, 2)*hyperbolic_sine(q, hpower) for q, weight in weighted_energies)
        forward = sum(weight*hyperbolic_cosine(q, hpower-2) for q, weight in weighted_energies)
        backward = sum(weight*hyperbolic_cosine(q, hpower+2) for q, weight in weighted_energies)
        scalar_ok = scalar_ok and bool(negative_difference >= coefficient*(current-midpoint)) and bool(current > midpoint)
        centered_ok = centered_ok and s.expand(negative_difference+(forward-backward)/2) == 0
    record(
        "complete_rational_positive_spectral_fixtures_both_parities",
        scalar_ok,
        "Four periods, all four displayed nonnegative spectral terms including the zero-energy term, both thermal images; algebraic fixtures only.",
    )
    record(
        "exact_centered_difference_in_the_same_fixtures",
        centered_ok,
        "Checks the original centered difference with sinh(E), including the two neighboring time values in each complete rational fixture.",
    )

    budget, w, q, rho, n = s.symbols("budget w q rho n", positive=True)
    tolerance = rho*w/(2*budget*(n*q+rho))
    determinant_bound = (w-2*budget*tolerance)/q
    mass_bound = n*2*budget*tolerance/determinant_bound
    record(
        "exact_residual_tolerance_determinant_and_both_quotients",
        s.cancel(determinant_bound-n*w/(n*q+rho)) == 0
        and s.cancel(mass_bound-rho) == 0,
        "Exact rational substitution in the complete common coefficient budget; q is the numerical price 2+|A0|.",
    )

    beta, k0, logn = s.symbols("beta K0 logN", positive=True)
    cap = s.Rational(1, 2592)
    cap_ratio = 1+6/(n*(1-cap)*beta)+12*n**3*cap/((1-cap)*beta)
    running_ratio = 1+k0*(3*n**4+3888)/(2591*n*logn)
    record(
        "signed_whole_cap_and_running_coupling_arithmetic",
        s.cancel(cap_ratio.subs(beta, 4*logn/k0)-running_ratio) == 0
        and s.Rational(1, 1)/(1-cap) == s.Rational(2592, 2591),
        "Exact worst-case signed mass-cap substitution; no assumed Pfaffian sign or tuned-domain inclusion.",
    )

    b, m = s.symbols("b m", real=True)
    current_budget = 2**28*n**3*(b/beta)**2
    mass_response_budget = 2**28*n**4*(6*n**3+1)/(1+m)*(b/beta)**2
    beta_response_budget = 2**41*n**7*(beta+b/beta)*(b/beta)**2
    exact_products = s.cancel(2*current_budget*mass_response_budget-2**57*n**7*(6*n**3+1)/(1+m)*(b/beta)**4) == 0
    exact_products = exact_products and s.cancel(2*current_budget*beta_response_budget-2**70*n**10*(beta+b/beta)*(b/beta)**4) == 0
    exact_products = exact_products and s.Rational(3, 72)+s.Rational(2, 36) == s.Rational(7, 72)
    exact_products = exact_products and s.Rational(7, 72) < 1
    # Dividing by the conditional Wronskian margin g^4 N^-9 adds N^9/g^4.
    exact_products = exact_products and 7+9 == 16 and 10+9 == 19
    record(
        "full_response_budget_products_and_cutoff_powers",
        exact_products,
        "The exact factors 2^57, 2^70, N^16, N^19 and 7/72 in the stated first-response bounds.",
    )

    fixture_c2 = hyperbolic_cosine(s.Rational(3, 2), 12)
    fixture_negative_difference = hyperbolic_sine(s.Rational(3, 2), 2)*hyperbolic_sine(s.Rational(3, 2), 12)
    fixture = {c1: 0, c2: fixture_c2, t1: 0, t2: 0, s1: -fixture_negative_difference, s2: 0, a0: 0}
    record(
        "positive_shape_does_not_supply_electric_response_without_residual_control",
        wronskian.subs(fixture) > 0 and delta.subs(fixture) == 0
        and residual1.subs(fixture) != 0
        and s.expand((2-a0)*delta-wronskian+c1*residual2-c2*residual1).subs(fixture) == 0,
        "Exact scalar positive-spectral and readout-algebra control with zero mixed electric response; not a Wilson-model counterexample.",
    )

    registry = json.loads(REGISTRY.read_text())
    expected_blobs = {
        "original_condition.md": "9212e1c3d7c4a84b014ac84a0318f58ddcfa21ba",
        "physical_current_discrete_wronskian.md": "fea56c07aefea11f69174a4652f3d9c40f340e37",
        "physical_current_two_time_bound.md": "7c9295241c1d17c75791f9d1cacf8eaf2e4f1109",
        "polynomial_full_current_response.md": "30eacc3a0a63b289689f6081e673376358205ea8",
        "coupled_response.md": "4c32c93fbb9aa86f740e7f27ea96af07aa9c3f98",
        "temporal_clover_sources.md": "3b7dba0c5327349111559c0e0d488c220c8fbc9e",
    }
    assert registry["input_commit"] == INPUT
    assert {item["name"]: item["git_blob_sha1"] for item in registry["sources"]} == expected_blobs
    assert all(len(item["sha256"]) == 64 and item["bytes"] > 0 for item in registry["sources"])
    for item in registry["local_dependencies"]:
        assert sha256(ROOT / item["path"]) == item["sha256"]

    return {
        "schema_version": 1,
        "input_commit": INPUT,
        "human_operator": "Li Botao",
        "author": "ChatGPT, GPT-6 Astra Pro, /root/physical_current",
        "proof_file": PROOF.name,
        "proof_sha256": sha256(PROOF),
        "verifier_file": Path(__file__).name,
        "verifier_sha256": sha256(Path(__file__)),
        "source_registry_sha256": sha256(REGISTRY),
        "local_dependencies": registry["local_dependencies"],
        "source_provenance": "Six immutable Git blobs were fetched and byte-hashed when the registry was created; this replay checks their recorded pin metadata, not a fresh network fetch.",
        "primary_grouped_checks": len(checks),
        "checks": checks,
        "all_passed": True,
        "scope": "Exact finite scalar/algebra verification of the stated residual application. No interacting Wilson quadrature, quantitative Wronskian lower margin, residual-domain nonemptiness, or milestone closure is certified.",
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--check", action="store_true")
    group.add_argument("--output", type=Path)
    args = parser.parse_args()
    result = verify()
    if args.check:
        recorded = json.loads(CERTIFICATE.read_text())
        if recorded != result:
            raise AssertionError("Recorded certificate differs from exact replay or frozen hashes")
    else:
        args.output.write_text(json.dumps(result, indent=2)+"\n")
    print(f"PASS: {result['primary_grouped_checks']} grouped exact checks; no quantitative interacting lower margin claimed.")


if __name__ == "__main__":
    main()
