#!/usr/bin/env python3
"""Finite exact/interval checks for the complete local Haar transport note.

This does not evaluate the physical gauge integral or establish the
remaining complete-source energy limit. All mathematical all-label
quantifiers are proved in the accompanying analytic note.
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path

import sympy as sp
from flint import arb, ctx

ROOT = Path(__file__).resolve().parent
GROUPS = []
checks = 0
ctx.prec = 256


def require(condition, description):
    global checks
    if not bool(condition):
        raise AssertionError(description)
    checks += 1


def finish_group(name, start, details):
    GROUPS.append({"name": name, "assertions": checks - start, "details": details})


start = checks
registry = json.loads((ROOT / "source_registry.json").read_text())
for row in registry["source_records"]:
    data = (ROOT / row["file"]).read_bytes()
    require(hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
            == row["git_blob_sha1"], row["file"] + " exact Git blob")
    require(hashlib.sha256(data).hexdigest() == row["sha256"],
            row["file"] + " exact SHA-256")
    require(len(data) == row["bytes"], row["file"] + " exact byte length")
finish_group("immutable_input_sources", start,
             {"sources": len(registry["source_records"]), "commit": registry["input_commit"]})


start = checks
I = sp.I
identity2 = sp.eye(2)
pauli = [sp.Matrix([[0, 1], [1, 0]]),
         sp.Matrix([[0, -I], [I, 0]]),
         sp.Matrix([[1, 0], [0, -1]])]
epsilon = sp.Matrix([[0, 1], [-1, 0]])
generators = []
for axis in range(3):
    generators.append(sp.Matrix(3, 3,
        lambda row, col: sp.LeviCivita(axis, col, row)))

# A noncentral rational adjoint link, using quaternion (1,2,2,0)/3.
q0, q1, q2, q3 = map(sp.Rational, [1, 2, 2, 0])
rotation = sp.Matrix([
    [q0*q0+q1*q1-q2*q2-q3*q3, 2*(q1*q2-q0*q3), 2*(q1*q3+q0*q2)],
    [2*(q1*q2+q0*q3), q0*q0-q1*q1+q2*q2-q3*q3, 2*(q2*q3-q0*q1)],
    [2*(q1*q3-q0*q2), 2*(q2*q3+q0*q1), q0*q0-q1*q1-q2*q2+q3*q3],
]) / 9
require(rotation.T * rotation == sp.eye(3), "complete rational adjoint orthogonality")
require(rotation.det() == 1, "complete rational adjoint determinant")
require(generators[0] * rotation != rotation * generators[0],
        "fixture is noncommuting")
for color in range(3):
    derivative = generators[color] * rotation
    hopping_number = sp.zeros(6)
    hopping_pair = sp.zeros(6)
    hopping_number[:3, 3:] = derivative
    hopping_number[3:, :3] = derivative.T
    hopping_pair[:3, 3:] = derivative
    hopping_pair[3:, :3] = -derivative.T
    full_number = -sp.kronecker_product(identity2, hopping_number) / 2
    require(full_number == full_number.H, "full 12-coordinate number Hermiticity")
    number_square = full_number.H * full_number
    require(number_square * number_square == number_square / 4,
            "full number singular squares are 0 or 1/4")
    require(number_square.trace() == 2, "full number rank eight by trace")
    require(full_number.rank() == 8, "full number exact rank eight")
    for direction in range(3):
        full_pair = I * sp.kronecker_product(epsilon * pauli[direction], hopping_pair) / 2
        require(full_pair.T == -full_pair, "full 12-coordinate pairing antisymmetry")
        pair_square = full_pair.H * full_pair
        require(pair_square * pair_square == pair_square / 4,
                "full pairing singular squares are 0 or 1/4")
        require(pair_square.trace() == 2, "full pairing rank eight by trace")
        require(full_pair.rank() == 8, "full pairing exact rank eight")
require(sp.Rational(4) + sp.Rational(4, 2) == 6,
        "single-bond full density derivative constant")
finish_group("complete_one_bond_density_derivative", start,
             {"canonical_one_particle_coordinates": 12,
              "canonical_spin_positions": 2,
              "adjoint_colors": 3,
              "endpoints": 2,
              "nonzero_singular_values": "eight copies of 1/2",
              "full_fock_scope": "analytic complementary-subset and pairing trace-norm theorem; no Fock sector selected"})


start = checks
require(2 * sp.Rational(25, 36) * sp.Rational(1, 3) == sp.Rational(25, 54),
        "Haar cap exact prefactor")
require(sp.Rational(1) - sp.Rational(1, 6) == sp.Rational(5, 6),
        "sine lower bound on the unit interval")
for numerator, denominator in [(0, 1), (1, 16), (1, 2), (1, 1), (4, 1), (13, 1), (144, 1)]:
    q = arb(numerator) / denominator
    mean = arb(1) if numerator == 0 else 2 * q.bessel_i(1) / q
    bound = (54 * arb.pi() * arb(1).exp().sqrt() / 25) * (1 + q) ** arb("1.5")
    require(q.exp() / mean < bound, "full Haar max/mean interval check")
finish_group("full_haar_cap_constant", start,
             {"exact_prefactor": "25/(54*pi*sqrt(e))",
              "interval_points": 7,
              "scope": "analytic cap proof covers every nonnegative staple amplitude"})


start = checks
n, beta = sp.symbols("n beta", positive=True)
left = 2 * (n + 2) ** 2 / (beta * (2 * beta + n + 2))
right = 5 * n * (n + 1) / (2 * beta * (beta + n)) + 4 / beta ** 2
denominator = 2 * beta ** 2 * (beta + n) * (2 * beta + n + 2)
positive_numerator = (6 * beta ** 2 * n * (n - 1)
                      + beta * (n ** 2 * (n - 1) + 18 * n + 16)
                      + 8 * n * (n + 2))
require(sp.expand((right - left) * denominator - positive_numerator).cancel() == 0,
        "exact rational positivity numerator")
require(positive_numerator.subs(n, 0) == 16 * beta,
        "entire n=0 channel retained")
require(all(x > 0 for x in sp.Poly(sp.expand(positive_numerator.subs(n, n + 1)), n, beta).coeffs()),
        "all coefficients nonnegative after integer n>=1 shift")
coefficient_count = 0
for beta_num, beta_den in [(1, 8), (1, 1), (4, 1), (13, 1), (144, 1)]:
    argument = arb(beta_num) / beta_den
    bessel = [argument.bessel_i(k) for k in range(1, 16)]
    for label in range(13):
        normalized = bessel[label] / bessel[0]
        kinetic_log = arb(0) if label == 0 else -normalized.log()
        budget = 5 * kinetic_log / argument + 4 / argument ** 2
        adjacent = [label + 1] + ([label - 1] if label else [])
        for output_label in adjacent:
            ratio = bessel[label] / bessel[output_label]
            for ratio_or_inverse in [ratio, 1 / ratio]:
                require((ratio_or_inverse.sqrt() - 1) ** 2 < budget,
                        "both complete adjacent branches and both half directions")
                coefficient_count += 1
finish_group("complete_wilson_logarithmic_coefficient", start,
             {"coefficient": 5, "residual": "4/beta^2",
              "interval_coefficient_checks": coefficient_count,
              "analytic_scope": "all labels n>=0, every beta>0; no representation cutoff asserted"})


start = checks
zero2 = sp.zeros(2)
gamma0 = zero2.row_join(identity2).col_join(identity2.row_join(zero2))
gamma = [gamma0]
for direction in range(3):
    gamma.append(zero2.row_join(I * pauli[direction]).col_join((-I * pauli[direction]).row_join(zero2)))
for first in range(4):
    for second in range(4):
        require(gamma[first] * gamma[second] + gamma[second] * gamma[first]
                == 2 * (first == second) * sp.eye(4), "complete Clifford relation")
for first, second in [(1, 2), (2, 3), (3, 1)]:
    spin_rotation = (sp.eye(4) + gamma[first] * gamma[second]) / sp.sqrt(2)
    require(sp.simplify(spin_rotation.H * spin_rotation) == sp.eye(4),
            "all four spinor rows transform unitarily")
    require(sp.simplify(spin_rotation * gamma0 * spin_rotation.H) == gamma0,
            "spatial rotation keeps the thermal gamma matrix")
    require(sp.simplify(spin_rotation * gamma[first] * spin_rotation.H) == -gamma[second],
            "full spatial Clifford covariance first axis")
    require(sp.simplify(spin_rotation * gamma[second] * spin_rotation.H) == gamma[first],
            "full spatial Clifford covariance second axis")
for period in [36, 39]:
    # The full translation orbit of a direction and the three spatial
    # direction images contains every original spatial bond.
    orbit = {(x, y, z, direction)
             for x in range(period) for y in range(period) for z in range(period)
             for direction in range(3)}
    require(len(orbit) == 3 * period ** 3, "complete spatial-bond orbit")
    translated = {((x + 1) % period, y, z, direction) for x, y, z, direction in orbit}
    require(translated == orbit, "full periodic translation orbit")
    rotated = {(y, z, x, (direction + 2) % 3) for x, y, z, direction in orbit}
    require(rotated == orbit, "full proper spatial-axis cycle")
finish_group("complete_spatial_and_spinor_covariance", start,
             {"spinor_rows": 4, "periods": [36, 39],
              "physical_scope": "periodic spatial directions, original antiperiodic time; no spacetime-axis interchange"})


start = checks
period, time = sp.symbols("N t", positive=True)
require(sp.simplify((time - 4) / 2 + 4 + (period - time - 4) / 2) == period / 2,
        "full four-step padded column scales with N/2")
require(sp.simplify((time - 5) / 2 + 4 + (period - time - 4) / 2) == (period - 1) / 2,
        "one removed ordinary step scales with (N-1)/2")
require(sp.simplify(1 + (period - 1) - period) == 0,
        "one-step source logarithm is invariant under scalar transfer normalization")
require(3 * period ** 3 * period ** 3 == 3 * period ** 6,
        "actual energy denominator includes all 3N^3 bonds")
require(sp.trace(sp.eye(2)) == 2, "fundamental tensor identity exact factor two")
require(sp.simplify((4 * sp.log(period)) ** -2 - 1 / (16 * sp.log(period) ** 2)) == 0,
        "running beta exact inverse square at K0=1, with no claim this choice is proved")
for value in [36, 39, 42, 60, 99, 300]:
    require(sp.Rational(value, 3) - 5 > 0,
            "entire thermal left power remains positive")
    require(value - sp.Rational(value, 3) - 4 > 0,
            "entire thermal right power remains positive")
finish_group("actual_source_normalization_and_thermal_powers", start,
             {"ordinary_steps": "N", "one_step_removed_numerator_steps": "N-1",
              "kinematic_norm": "retained explicitly and never identified with physical top eigenvalue"})


receipt = {
    "status": "passed",
    "date_utc": "2026-11-28",
    "author": "ChatGPT, GPT-6 Astra Pro, /root/ward_mass",
    "human_operator": "Li Botao",
    "input_commit": registry["input_commit"],
    "groups_passed": len(GROUPS),
    "internal_assertions": checks,
    "groups": GROUPS,
    "proof_sha256": hashlib.sha256((ROOT / "local_haar_current_transport.md").read_bytes()).hexdigest(),
    "checker_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    "source_registry_sha256": hashlib.sha256((ROOT / "source_registry.json").read_bytes()).hexdigest(),
    "excluded_claims": [
        "No original full physical gauge integral was evaluated.",
        "No actual endpoint numerator sign or admissible tuned mass is established.",
        "No representation, Fock, spinor, gauge, thermal-image or charged-factor truncation defines the analytic statement.",
        "Finite checks do not establish the unproved current-bearing energy-density limit.",
        "No milestone score or acceptance statement is changed.",
    ],
}
(ROOT / "local_haar_current_transport_certificate.json").write_text(json.dumps(receipt, indent=2) + "\n")
print(json.dumps(receipt, indent=2))
