#!/usr/bin/env python3
"""Exact finite checks of the original electric/magnetic derivative theorem.

The written proof handles the complete physical operators at arbitrary admitted
cutoff. This verifier checks its magnetic four-clover calculation, exact
constant-test inverse, full spinor factors, thermal differences, and real Gram
algebra. It does not evaluate a physical Wilson integral or certify tuning.
Source provenance is recorded separately from the scientific group count.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from pathlib import Path

import sympy as sp


ROOT = Path(__file__).resolve().parent
INPUT = "1720a3f3f4ee8fa7eec212b41b415f98b860664a"
CHECKS: list[dict] = []
ASSERTIONS = 0


def zero(value):
    if isinstance(value, sp.MatrixBase):
        return all(sp.cancel(sp.expand(entry)) == 0 for entry in value)
    return sp.cancel(sp.expand(value)) == 0


def record(name, conditions, details):
    global ASSERTIONS
    conditions = list(conditions)
    ASSERTIONS += len(conditions)
    if not all(bool(condition) for condition in conditions):
        bad = [i for i, condition in enumerate(conditions) if not bool(condition)]
        raise AssertionError((name, bad))
    CHECKS.append({"name": name, "passed": True,
                   "assertions": len(conditions), "details": details})


def pin(path):
    data = path.read_bytes()
    return {
        "bytes": len(data),
        "sha256": hashlib.sha256(data).hexdigest(),
        "git_blob": hashlib.sha1(
            b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest(),
    }


def provenance():
    registry = json.loads((ROOT / "source_registry.json").read_text())
    assert registry["input_commit"] == INPUT
    for source in registry["sources"]:
        actual = pin(ROOT / source["local_path"])
        for key in ("bytes", "sha256", "git_blob"):
            assert actual[key] == source[key], (source["local_path"], key)
        assert "/blob/" + INPUT + "/" in source["url"]
    return {"name": "exact_input_source_bytes", "passed": True,
            "source_count": len(registry["sources"]),
            "excluded_from_scientific_count": True,
            "registry_sha256": pin(ROOT / "source_registry.json")["sha256"]}


def original_frame():
    pauli = [sp.Matrix([[0, 1], [1, 0]]),
             sp.Matrix([[0, -sp.I], [sp.I, 0]]),
             sp.diag(1, -1)]
    nil = sp.zeros(2)
    gamma = [sp.BlockMatrix([[nil, sp.eye(2)],
                            [sp.eye(2), nil]]).as_explicit()]
    gamma += [sp.BlockMatrix([[nil, sp.I * sigma],
                             [-sp.I * sigma, nil]]).as_explicit()
              for sigma in pauli]
    charge = gamma[2] * gamma[0]
    reflected = -charge * gamma[0]
    return pauli, [-sp.I * sigma / 2 for sigma in pauli], gamma, reflected


def leaves(left, right):
    return [left * right * left.inv() * right.inv(),
            right * left.inv() * right.inv() * left,
            left.inv() * right.inv() * left * right,
            right.inv() * left * right * left.inv()]


def clover(left, right):
    return sp.simplify(sum((leaf - leaf.inv()
                           for leaf in leaves(left, right)), sp.zeros(2)) / 8)


def adjoint(link, generators):
    return sp.simplify(sp.Matrix(3, 3, lambda row, column:
        -2 * sp.trace(generators[row] * link *
                      generators[column] * link.inv())))


def clover_and_kinetic_checks(pauli, generators):
    z = sp.symbols("z", positive=True)
    kappa = sp.symbols("kappa", positive=True)
    first = sp.diag(z, 1 / z)
    second = (sp.eye(2) + sp.I * pauli[0]) / sp.sqrt(2)
    third = sp.eye(2)
    complete = clover(first, second)
    expected = sp.Matrix([[0, sp.I * (z**2 - z**-2)],
                          [-sp.I * (z**2 - z**-2), 0]]) / 4
    colour = sp.simplify(sp.Matrix([
        -2 * sp.trace(generator * complete) for generator in generators]))
    record("all_four_original_magnetic_clover_leaves", [
        len(leaves(first, second)) == 4,
        zero(complete - expected),
        zero(colour - sp.Matrix([0, -sp.I * (z**2 - z**-2) / 2, 0])),
        zero(clover(first, third)), zero(clover(second, third)),
        zero(complete.trace()),
    ], {"four_leaves_retained": True, "all_three_colour_positions": True,
        "other_original_planes": ["13", "23"]})

    rotations = [adjoint(link, generators) for link in (first, second, third)]
    kinetic = sp.simplify(sp.eye(3) - kappa * sum(
        (rotation + rotation.inv() for rotation in rotations), sp.zeros(3)))
    expected_kinetic = sp.diag(1 - kappa * (z**2 + z**-2 + 4),
                               1 - kappa * (z**2 + z**-2 + 2),
                               1 - 4 * kappa)
    record("full_adjoint_zero_momentum_kinetic_matrix", [
        zero(rotations[0] + rotations[0].inv()
             - sp.diag(z**2 + z**-2, z**2 + z**-2, 2)),
        zero(rotations[1] + rotations[1].inv() - sp.diag(2, 0, 0)),
        zero(rotations[2] - sp.eye(3)),
        zero(kinetic - expected_kinetic),
        all(zero(rotation.T * rotation - sp.eye(3)) for rotation in rotations),
    ], {"includes_all_three_original_directions": True,
        "identity_spinor_multiplicity_is_retained": True})
    return z, kappa, colour, rotations, kinetic


def complete_periodic_checks(z, rotations):
    # These are complete finite spatial row fixtures, not a field integral.
    # Every site and all original colour entries participate.
    kappa = sp.Rational(1296, 10369)  # m = +1/2592, exactly.
    numeric = [sp.simplify(rotation.subs(z, 2)) for rotation in rotations]
    backward = [rotation.inv() for rotation in numeric]
    expected = 1 - kappa * (sp.Rational(4) + sp.Rational(1, 4) + 2)
    conditions = []
    sizes = []
    for period in (12, 15):
        sites = list(itertools.product(range(period), repeat=3))
        # The full original constant-test coefficient on this family.
        values = {(site, colour): sp.Integer(colour == 1)
                  for site in sites for colour in range(3)}
        actual_sum = sp.Integer(0)
        all_rows = True
        for site in sites:
            for colour in range(3):
                actual = values[(site, colour)]
                for direction in range(3):
                    forward_site = list(site)
                    backward_site = list(site)
                    forward_site[direction] = (site[direction] + 1) % period
                    backward_site[direction] = (site[direction] - 1) % period
                    forward_site, backward_site = tuple(forward_site), tuple(backward_site)
                    for other_colour in range(3):
                        actual -= kappa * (
                            numeric[direction][colour, other_colour]
                            * values[(forward_site, other_colour)]
                            + backward[direction][colour, other_colour]
                            * values[(backward_site, other_colour)])
                all_rows &= zero(actual - expected * values[(site, colour)])
                if colour == 1:
                    actual_sum += actual
        conditions.extend([all_rows, zero(actual_sum - period**3 * expected),
                           len(values) == 3 * period**3])
        sizes.append({"period": period, "spatial_sites": period**3,
                      "complete_colour_rows": 3 * period**3})
    record("full_periodic_constant_test_identity", conditions,
           {"fixtures": sizes, "physical_compact_integral_evaluated": False,
            "inverse_identity_uses_the_analytic_full_operator_argument": True})


def vacuum_and_spinor_checks(z, kappa, colour, kinetic, gamma):
    period = sp.symbols("N", positive=True, integer=True)
    complete_colour_scalar = sp.simplify(
        2 * kappa * period**3 * (colour.T * kinetic.inv() * colour)[0])
    expected = (-kappa * period**3 * (z**2 - z**-2)**2 /
                (2 * (1 - kappa * (z**2 + z**-2 + 2))))
    embedding = sp.Matrix([[0, 0], [0, 0], [1, 0], [0, 1]])
    magnetic_output = gamma[1] * gamma[2] * embedding
    electric_output = gamma[0] * gamma[2] * embedding
    scale = sp.symbols("exp_E", positive=True)
    twist = ((scale + 1 / scale) * sp.eye(4)
             + (scale - 1 / scale) * gamma[0]) / 2
    inverse_twist = twist.subs(scale, 1 / scale)
    conditions = [zero(complete_colour_scalar - expected)]
    conditions.extend(zero(gamma[i] * gamma[j] + gamma[j] * gamma[i]
                           - (2 * sp.eye(4) if i == j else sp.zeros(4)))
                      for i in range(4) for j in range(4))
    conditions.extend([
        zero(magnetic_output.H * magnetic_output - sp.eye(2)),
        zero(electric_output.H * electric_output - sp.eye(2)),
        zero(twist * inverse_twist - sp.eye(4)),
        zero(inverse_twist * twist * magnetic_output - magnetic_output),
        zero(inverse_twist * twist * electric_output - electric_output),
        sp.simplify(twist.det()) == 1,
    ])
    record("complete_colour_contraction_and_full_spinor_poles", conditions,
           {"complete_output_spinor_rows": 4, "open_canonical_input_rows": 2,
            "distinct_coherent_orders_imported_from_exact_source": True,
            "constant_invertible_spinor_twist_cannot_remove_either_pole": True})


def cap_and_pole_checks(z, kappa):
    mass = sp.symbols("m", real=True)
    period = sp.symbols("N", positive=True, integer=True)
    denominator = 1 - kappa * (z**2 + z**-2 + 2)
    derivative = sp.diff(denominator, z)
    conditions = [
        zero(derivative + 2 * kappa * (z - z**-3)),
        zero(derivative + 2 * kappa * (z**4 - 1) / z**3),
        sp.Rational(6) - sp.Rational(2, 2592) > 2,
        sp.Rational(3) - sp.Rational(1, 2592) > 1,
        0 < sp.Rational(1296, 10369) < sp.Rational(1296, 10367) < sp.Rational(1, 6),
        zero((z**2 - z**-2)**2 - ((z**2 + z**-2)**2 - 4)),
        zero(-kappa * period**3 * ((6 + 2 * mass)**2 - 4) / 2
             + 2 * kappa * period**3 * (mass + 2) * (mass + 4)),
    ]
    for endpoint in (-sp.Rational(1, 2592), sp.Integer(0), sp.Rational(1, 2592)):
        squared_root = endpoint + 3 + sp.sqrt((endpoint + 3)**2 - 1)
        original_kappa = 1 / (2 * (endpoint + 4))
        conditions.extend([
            sp.simplify(squared_root + 1 / squared_root - (6 + 2 * endpoint)) == 0,
            sp.simplify(1 - original_kappa * (squared_root + 1 / squared_root + 2)) == 0,
            ((6 + 2 * endpoint)**2 - 4) > 0,
        ])
    record("cap_wide_simple_pole_arithmetic", conditions,
           {"mass_cap": "[-1/2592,1/2592]",
            "positive_squared_root": "m+3+sqrt((m+3)^2-1)",
            "annular_holomorphy_and_physical_preimage_are_analytic_proofs": True})


def both_image_checks():
    larger, smaller = sp.symbols("larger smaller", positive=True)
    conditions = []
    fixtures = []
    for period in (12, 15):
        for time in range(4, (period + 1) // 2):
            if 2 * time >= period:
                continue

            def ordered_pair(at):
                return (larger**(2 * (period - at - 2)) * smaller**(2 * (at - 2))
                        + smaller**(2 * (period - at - 2)) * larger**(2 * (at - 2)))

            ratio = larger / smaller
            prefactor = 2 * (larger * smaller)**(period - 4)
            cosh_hE = (ratio**(period - 2 * time) + ratio**(-period + 2 * time)) / 2
            sinh_hE = (ratio**(period - 2 * time) - ratio**(-period + 2 * time)) / 2
            sinh_E = (ratio**2 - ratio**-2) / 2
            conditions.extend([
                zero(ordered_pair(time) - prefactor * cosh_hE),
                zero(-(ordered_pair(time + 1) - ordered_pair(time - 1)) / 2
                     - prefactor * sinh_E * sinh_hE),
            ])
            fixtures.append({"N": period, "t": time, "twice_h": period - 2 * time})
    record("both_thermal_images_and_exact_centered_difference", conditions,
           {"even_and_odd_periods": True, "fixtures": fixtures,
            "equal_energy_derivative": "exactly zero"})


def full_mixed_readout_checks(gamma, reflected):
    complete = sp.Matrix([1 + sp.I, 2 - sp.I, -1 + 2 * sp.I, 3 + sp.I])
    electric = sp.Matrix([2 - sp.I, -2 + 3 * sp.I, 1 + sp.I, -3 + 2 * sp.I])
    reverse_complete = reflected * sp.conjugate(complete)
    reverse_electric = reflected * sp.conjugate(electric)
    mixed = sp.re((complete.H * electric)[0])
    gamma_mixed = sp.re((complete.H * gamma[0] * electric)[0])
    reverse_mixed = sp.re((reverse_complete.H * reverse_electric)[0])
    reverse_gamma_mixed = sp.re((reverse_complete.H * gamma[0] * reverse_electric)[0])
    conditions = [zero(reflected.H * reflected - sp.eye(4)),
                  zero(reflected.H * gamma[0] * reflected + gamma[0]),
                  mixed != 0, gamma_mixed != 0,
                  zero(reverse_mixed - mixed),
                  zero(reverse_gamma_mixed + gamma_mixed)]
    period, time = 15, 5
    larger, smaller = sp.Integer(3), sp.Integer(2)

    def pair(at, insert_gamma):
        forward_weight = larger**(2 * (period - at - 2)) * smaller**(2 * (at - 2))
        reverse_weight = smaller**(2 * (period - at - 2)) * larger**(2 * (at - 2))
        if insert_gamma:
            return forward_weight * reverse_gamma_mixed + reverse_weight * gamma_mixed
        return forward_weight * reverse_mixed + reverse_weight * mixed

    ratio = larger / smaller
    prefactor = 2 * (larger * smaller)**(period - 4)
    sinh_E = (ratio**2 - ratio**-2) / 2
    cosh_hE = (ratio**(period - 2 * time) + ratio**(-period + 2 * time)) / 2
    sinh_hE = (ratio**(period - 2 * time) - ratio**(-period + 2 * time)) / 2
    conditions.extend([
        zero(pair(time, True) + prefactor * sinh_hE * gamma_mixed),
        zero((pair(time + 1, False) - pair(time - 1, False)) / 2
             + prefactor * sinh_E * sinh_hE * mixed),
        zero((pair(time + 1, True) - pair(time - 1, True)) / 2
             - prefactor * sinh_E * cosh_hE * gamma_mixed),
    ])
    record("original_coherent_adjoint_and_both_mixed_readout_signs", conditions,
           {"all_four_spinor_positions": True,
            "fixture_is_full_spinor_algebra_not_a_Wilson_measure": True,
            "normalization_is_common_original_N_cubed_Z": True})


def real_gram_checks():
    electric, mixed, magnetic = sp.symbols("electric mixed magnetic", real=True)
    first, second = sp.symbols("first second", real=True)
    gram = sp.Matrix([[electric, mixed], [mixed, magnetic]])
    vector = sp.Matrix([first, second])
    full = electric + 2 * mixed + magnetic
    tau1 = -(electric + mixed)
    determinant = gram.det()
    conditions = [
        zero((vector.T * gram * vector)[0]
             - (first**2 * electric + 2 * first * second * mixed + second**2 * magnetic)),
        zero(2 * tau1 - (magnetic - electric - full)),
        zero(tau1.subs(mixed, -electric)),
        zero(full.subs(mixed, -electric) - (magnetic - electric)),
        zero(determinant.subs(mixed, -electric)
             - electric * full.subs(mixed, -electric)),
        zero(2 * tau1 + full - (magnetic - electric)),
        zero(gram - gram.T),
    ]
    record("real_derivative_gram_and_exact_cancellation_constraints", conditions,
           {"positivity_on_real_source_span_only": True,
            "tau1_zero_requires_magnetic_equals_electric_plus_full": True,
            "magnetic_dominance_comparison_is_not_supplied": True,
            "no_root_or_multiplicity_inference": True})


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path,
                        default=ROOT / "original_electric_magnetic_derivative_gram_certificate.json")
    arguments = parser.parse_args()
    provenance_result = provenance()
    pauli, generators, gamma, reflected = original_frame()
    z, kappa, colour, rotations, kinetic = clover_and_kinetic_checks(pauli, generators)
    complete_periodic_checks(z, rotations)
    vacuum_and_spinor_checks(z, kappa, colour, kinetic, gamma)
    cap_and_pole_checks(z, kappa)
    both_image_checks()
    full_mixed_readout_checks(gamma, reflected)
    real_gram_checks()
    assert len(CHECKS) == 8
    certificate = {
        "schema": "original-electric-magnetic-derivative-gram-exact-checks-v1",
        "input_commit": INPUT,
        "author": "ChatGPT GPT-6 Astra Pro /root/independent_science",
        "human_operator": "Li Botao",
        "primary_scientific_group_count": len(CHECKS),
        "assertions_inside_groups_not_additional_checks": ASSERTIONS,
        "checks": CHECKS,
        "provenance_excluded_from_scientific_count": [provenance_result],
        "proof": pin(ROOT / "original_electric_magnetic_derivative_gram.md"),
        "verifier": pin(Path(__file__).resolve()),
        "scientific_scope": (
            "Exact finite magnetic-clover, full colour/spinor, centered thermal and real Gram algebra. "
            "The written proof establishes complete physical noncommutation and strict real derivative "
            "Gram positivity by physical polynomial tests and entire Wilson convolution; finite checks "
            "do not replace that analytic proof or compute a physical integral."),
        "acceptance_scope": (
            "No actual admissible Ward zero, prescribed-coupling residual sequence, compatible trajectory, "
            "or critical source identification is supplied. Score and criteria unchanged at 202/5=40.40."),
    }
    arguments.output.write_text(json.dumps(certificate, indent=2) + "\n")
    print(json.dumps({"passed": True, "primary_scientific_groups": len(CHECKS),
                      "source_provenance_groups_excluded": 1,
                      "sources": provenance_result["source_count"],
                      "assertions_inside_groups": ASSERTIONS,
                      "certificate": str(arguments.output)}, indent=2))


if __name__ == "__main__":
    main()
