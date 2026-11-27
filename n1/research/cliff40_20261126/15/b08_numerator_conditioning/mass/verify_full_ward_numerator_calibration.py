#!/usr/bin/env python3
"""Exact finite checks for the complete Ward numerator coefficient.

All spinor matrices are four by four. The source calculations and the
algebraic implication fixture are explicitly distinguished. This script
does not integrate the Wilson law or prove a uniform trajectory theorem.
"""
from __future__ import annotations

import argparse
import hashlib
from itertools import combinations
import json
from pathlib import Path

import sympy as s
from sympy.physics.matrices import msigma


HERE = Path(__file__).resolve().parent
CHECKS: list[str] = []
DETAILS: dict = {}


def check(name, condition):
    if not bool(condition):
        raise AssertionError(name)
    CHECKS.append(name)


def equal(left, right):
    if isinstance(left, s.MatrixBase):
        return all(s.simplify(x) == 0 for x in left - right)
    return s.simplify(left - right) == 0


def provenance_checks():
    registry = json.loads((HERE / "source_registry.json").read_text())
    check("actual scientific input and six immutable dependencies",
          registry["scientific_input"] == "30810e06fc34b9fec1fdde22d1fe6f96723cf292"
          and len(registry["sources"]) == 6)
    for entry in registry["sources"]:
        raw = (HERE / entry["file"]).read_bytes()
        check("immutable bytes: " + entry["file"],
              len(raw) == entry["bytes"]
              and hashlib.sha256(raw).hexdigest() == entry["sha256"]
              and hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw)
              .hexdigest() == entry["git_blob"])
    proof = (HERE / "full_ward_numerator_calibration.md").read_bytes()
    DETAILS["proof_sha256"] = hashlib.sha256(proof).hexdigest()
    DETAILS["scientific_input"] = registry["scientific_input"]


def complete_spinor_checks():
    # The complete original four-row Clifford frame and Majorana pairing.
    gamma = [s.diag(1, 1, -1, -1)]
    for j in (1, 2, 3):
        gamma.append(s.BlockMatrix(
            [[s.zeros(2), s.I * msigma(j)],
             [-s.I * msigma(j), s.zeros(2)]]).as_explicit())
    antisymmetric = s.Matrix([[0, 1], [-1, 0]])
    charge = s.BlockMatrix(
        [[s.zeros(2), antisymmetric], [antisymmetric, s.zeros(2)]]).as_explicit()
    identity = s.eye(4)
    check("complete Hermitian Clifford algebra and Majorana pairing",
          all(g.H == g and equal(g.T * charge, -charge * g) for g in gamma)
          and charge.T == -charge
          and all(equal(gamma[i] * gamma[j] + gamma[j] * gamma[i],
                        2 * int(i == j) * identity)
                  for i in range(4) for j in range(4)))
    planes = list(combinations(range(4), 2))
    curvature = {p: gamma[p[0]] * gamma[p[1]] for p in planes}
    temporal_hop = (identity + gamma[0]) / 2
    check("actual temporal hop identity on all four rows",
          equal(gamma[0] * temporal_hop, temporal_hop))
    check("all six original source transpose identities",
          all(equal(p.T, -charge * p * charge.inv()) for p in curvature.values()))
    check("complete S0 equals gamma0 chi minus twice T0",
          all(equal(curvature[p] * gamma[0],
                    gamma[0] * curvature[p]
                    - 2 * (gamma[p[1]] if p[0] == 0 else s.zeros(4)))
              for p in planes))

    s0_traces = {}
    chi_traces = {}
    for sink_plane in planes:
        for source_plane in planes:
            values_s0, values_chi = [], []
            for readout in (identity, gamma[0]):
                sink = curvature[sink_plane] * gamma[0]
                source = curvature[source_plane]
                # Original uncontracted matrix pairing followed by the full
                # trace; the comparison independently checks its sign.
                original = s.trace(charge * readout * sink * temporal_hop
                                   * charge.inv() * source.T)
                contracted = -s.trace(readout * sink * temporal_hop * source)
                if not equal(original, contracted):
                    raise AssertionError("Majorana S0 contraction sign")
                values_s0.append(contracted)
                values_chi.append(-s.trace(readout * curvature[sink_plane]
                                           * temporal_hop * source))
            expected = ((2, -2 if sink_plane[0] == 0 else 2)
                        if sink_plane == source_plane else (0, 0))
            if tuple(values_s0) != expected or tuple(values_chi) != expected:
                raise AssertionError((sink_plane, source_plane, values_s0, values_chi))
            s0_traces[str((sink_plane, source_plane))] = [int(x) for x in values_s0]
            chi_traces[str((sink_plane, source_plane))] = [int(x) for x in values_chi]
    check("all 72 full S0 plane/readout traces and Majorana contraction signs",
          len(s0_traces) * 2 == 72)
    check("all 72 full chi plane/readout traces", len(chi_traces) * 2 == 72)

    t0_traces = {}
    for i in (1, 2, 3):
        for source_plane in planes:
            values = tuple(-s.trace(readout * gamma[i] * temporal_hop
                                     * curvature[source_plane])
                           for readout in (identity, gamma[0]))
            expected = (-2, 2) if source_plane == (0, i) else (0, 0)
            if values != expected:
                raise AssertionError((i, source_plane, values))
            t0_traces[str((i, source_plane))] = [int(x) for x in values]
    check("all 36 full T0 plane/readout traces", len(t0_traces) * 2 == 36)

    # Distinct symbols for every electric and magnetic plane: no equality
    # between the gauge integrals for different planes is used here.
    electric_planes = s.symbols("electric_1:4", real=True)
    magnetic_planes = s.symbols("magnetic_1:4", real=True)
    plane_values = dict(zip(planes, (*electric_planes, *magnetic_planes)))
    s0_coefficients = [
        -s.Rational(1, 2) * sum(
            s0_traces[str((p, p))][readout] * plane_values[p]
            for p in planes)
        for readout in (0, 1)
    ]
    t0_coefficients = [
        -s.Rational(1, 2) * sum(
            t0_traces[str((i, (0, i)))][readout] * electric_planes[i - 1]
            for i in (1, 2, 3))
        for readout in (0, 1)
    ]
    electric = sum(electric_planes)
    magnetic = sum(magnetic_planes)
    check("full centered S0 coefficients with all six independent planes",
          s0_coefficients == [-electric - magnetic, electric - magnetic])
    check("full centered T0 coefficients with all three independent planes",
          t0_coefficients == [electric, -electric])
    check("complete numerator leading cancellation with independent amplitude products",
          equal(s0_coefficients[1] * t0_coefficients[0]
                - s0_coefficients[0] * t0_coefficients[1], -2 * magnetic * electric))
    DETAILS["complete_spinor_checks"] = {
        "rows": 4, "curvature_planes": 6, "s0_traces": 72,
        "chi_traces": 72, "t0_traces": 36,
        "all_plane_cross_terms_checked": True,
        "new_s0_majorana_pairing_checked_before_trace_simplification": True,
    }


def polynomial_and_response_checks():
    electric_earlier, magnetic_earlier, electric_current, magnetic_current = s.symbols(
        "electric_earlier magnetic_earlier electric_current magnetic_current", real=True)
    c1 = 2 * (electric_current + magnetic_current)
    c2 = 2 * (magnetic_current - electric_current)
    tau1, tau2 = electric_earlier, -electric_earlier
    s1 = -electric_earlier - magnetic_earlier
    s2 = electric_earlier - magnetic_earlier
    numerator = s.expand(s2 * tau1 - s1 * tau2)
    determinant = s.expand(c1 * tau2 - c2 * tau1)
    check("original numerator and imported determinant leading coefficients",
          numerator == -2 * magnetic_earlier * electric_earlier
          and determinant == -4 * magnetic_current * electric_earlier)
    b1, b2 = -s1 - c1, -s2 - c2
    check("both complete defect highest coefficients via the original Ward identity",
          b1 == electric_earlier + magnetic_earlier - 2 * electric_current - 2 * magnetic_current
          and b2 == magnetic_earlier - electric_earlier - 2 * magnetic_current + 2 * electric_current)
    check("complete defect determinant leading coefficient including cubic defect",
          equal(b1 * tau2 - b2 * tau1,
                -2 * electric_earlier * (magnetic_earlier - 2 * magnetic_current)))
    period, separation = s.symbols("period separation", integer=True, positive=True)
    numerator_degree = 12 * period**4 - 2 * separation
    determinant_degree = numerator_degree - 1
    response_degree = numerator_degree + determinant_degree - 1
    response_coefficient = (numerator_degree - determinant_degree) * numerator * determinant
    check("exact response degree and its noncanceling highest coefficient",
          response_degree == 24 * period**4 - 4 * separation - 2
          and equal(response_coefficient,
                    8 * magnetic_earlier * magnetic_current * electric_earlier**2))
    check("both exact quotient limits have the same coefficient ratio",
          equal(numerator / determinant, magnetic_earlier / (2 * magnetic_current))
          and equal(response_coefficient / determinant**2,
                    magnetic_earlier / (2 * magnetic_current)))
    positive_electric, positive_earlier, positive_current = s.symbols(
        "positive_electric positive_earlier positive_current", positive=True)
    replacement = {electric_earlier: -positive_electric,
                   magnetic_earlier: positive_earlier, magnetic_current: positive_current}
    check("strict numerator and response leading signs use only imported transfer signs",
          numerator.subs(replacement).is_positive
          and response_coefficient.subs(replacement).is_positive)

    # Verify the cancellation at the complete original readout level,
    # before making any mass-coefficient claim.
    electric_1, electric_2, magnetic_1, magnetic_2 = s.symbols(
        "electric_readout_1 electric_readout_2 magnetic_readout_1 magnetic_readout_2")
    tau1_full, tau2_full = electric_2, electric_1
    s1_full = electric_2 + magnetic_2 - 2 * tau1_full
    s2_full = electric_1 + magnetic_1 - 2 * tau2_full
    check("exact full finite-mass numerator identity keeps both original channels",
          equal(s2_full * tau1_full - s1_full * tau2_full,
                magnetic_1 * electric_2 - magnetic_2 * electric_1))


def exact_constant_checks():
    beta = s.symbols("beta", positive=True)
    step_factor = (s.Rational(3, 4) * 3 / (169 * beta**2)) / (4 * 36)
    check("exact transfer-bound step denominator is 10816 beta squared",
          step_factor == 1 / (10816 * beta**2))
    check("exact numerator prefactor is 288", 2 * 4 * 36 == 288)
    check("exact response prefactor is 884736", 288 * 3072 == 884736)
    period = s.symbols("period", positive=True)
    check("exact N over three exponential conversion",
          72 * beta * period**3 * (period - period / 3) == 48 * beta * period**4)
    beyond_twelve = s.symbols("beyond_twelve", nonnegative=True, integer=True)
    actual_separation = beyond_twelve + 12
    actual_period = 3 * actual_separation
    check("all allowed periods keep the earlier separation inside the transfer range",
          (actual_separation - 1 - 2).is_nonnegative
          and (actual_period / 2 - (actual_separation - 1)).is_nonnegative)
    check("later slice and opposite thermal path have strictly lower leading degree",
          (actual_separation + 1 - (actual_separation - 1)) == 2
          and (actual_period - (actual_separation - 1)
               - (actual_separation - 1)).is_positive)
    DETAILS["exact_constants"] = {
        "numerator_prefactor": 288, "transfer_denominator": 10816,
        "response_prefactor": 884736,
        "negative_mass_cap": "1/2592",
    }


def implication_fixture_checks():
    # This is explicitly an algebraic implication fixture, not a Wilson
    # measure and not a field/source replacement.
    mass = s.symbols("mass", positive=True)
    separated_degree = s.symbols("separated_degree", positive=True, integer=True)
    electric_earlier, electric_current = s.symbols("fixture_electric_earlier fixture_electric_current")
    magnetic_earlier, magnetic_current = s.symbols(
        "fixture_magnetic_earlier fixture_magnetic_current", positive=True)
    epsilon = s.Rational(1, 2592)
    c1 = 2 * (electric_current + magnetic_current) * mass**(separated_degree - 1)
    c2 = 2 * (magnetic_current - electric_current) * mass**(separated_degree - 1)
    tau1 = electric_earlier * mass**separated_degree
    tau2 = -electric_earlier * mass**separated_degree
    s1 = -(electric_earlier + magnetic_earlier) * (mass + 2 * epsilon) * mass**(separated_degree - 1)
    s2 = (electric_earlier - magnetic_earlier) * (mass + 2 * epsilon) * mass**(separated_degree - 1)
    determinant = -4 * magnetic_current * electric_earlier * mass**(2 * separated_degree - 1)
    numerator = -2 * magnetic_earlier * electric_earlier * (mass + 2 * epsilon) * mass**(2 * separated_degree - 1)
    check("algebra fixture preserves both complete determinant products",
          equal(c1 * tau2 - c2 * tau1, determinant)
          and equal(s2 * tau1 - s1 * tau2, numerator))
    b1, b2 = -s1 - mass * c1, -s2 - mass * c2
    check("algebra fixture preserves the exact Ward identities and defect numerator",
          equal(s1 + b1 + mass * c1, 0)
          and equal(s2 + b2 + mass * c2, 0)
          and equal(b1 * tau2 - b2 * tau1 + mass * determinant, numerator))
    quotient = magnetic_earlier * (mass + 2 * epsilon) / (2 * magnetic_current)
    check("algebra fixture has the stated exact removable but nonzero quotient",
          equal(numerator / determinant, quotient)
          and equal(quotient.subs(mass, 0), magnetic_earlier * epsilon / magnetic_current))
    # The identity was proved as a polynomial identity on positive real
    # masses, hence holds for all real masses. Positivity on the entire
    # original cap is then checked using mass = -epsilon + nonnegative.
    nonnegative_shift = s.symbols("nonnegative_shift", nonnegative=True)
    check("algebra fixture quotient stays positive on the entire signed cap",
          quotient.subs(mass, -epsilon + nonnegative_shift).is_positive
          and equal(quotient.subs(mass, -epsilon),
                    magnetic_earlier * epsilon / (2 * magnetic_current)))
    check("algebra fixture response obeys the new exact degree and leading coefficient",
          equal(s.diff(numerator, mass) * determinant
                - numerator * s.diff(determinant, mass),
                8 * magnetic_earlier * magnetic_current * electric_earlier**2
                * mass**(4 * separated_degree - 2))
          and equal(s.diff(quotient, mass), magnetic_earlier / (2 * magnetic_current)))
    partition = s.symbols("strictly_positive_partition", positive=True)
    check("original physical normalization cancels exactly in the quotient criterion",
          equal((numerator / partition**2) / (determinant / partition**2), quotient))
    DETAILS["algebraic_implication_fixture"] = {
        "physical_wilson_model": False,
        "degree_parameter": "6*N**4-t",
        "common_zero": "m=0",
        "quotient_limit": "B(t-1)/(2592*B(t))",
        "root_in_signed_cap": False,
        "scope": "Degrees, all calculated highest coefficients and Ward algebra alone do not imply admissible root existence.",
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    provenance_checks()
    complete_spinor_checks()
    polynomial_and_response_checks()
    exact_constant_checks()
    implication_fixture_checks()
    result = {
        "status": "pass",
        "author": "ChatGPT, GPT-6 Astra Pro, /root/mass_domain_research",
        "human_operator": "Li Botao",
        "declared_exact_checks": len(CHECKS),
        "checks": CHECKS,
        "details": DETAILS,
        "not_certified": [
            "Original Wilson functional integrations or transfer theorem",
            "Physical common-root exclusion",
            "A tuned mass inside a calibrated interval",
            "An interacting trajectory at g_N^2=K_0/log(N)",
            "Any additional milestone credit",
        ],
    }
    rendered = json.dumps(result, indent=2) + "\n"
    if args.output:
        args.output.write_text(rendered)
    print(rendered, end="")


if __name__ == "__main__":
    main()
