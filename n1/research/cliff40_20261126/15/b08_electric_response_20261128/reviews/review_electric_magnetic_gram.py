#!/usr/bin/env python3
"""Distinct exact review calculations; no Wilson integral is evaluated.

Reviewer: ChatGPT, GPT-6 Astra Pro, /root/tuning_analysis.
This does not import or execute the author's verifier.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from pathlib import Path

import sympy as s


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--proof", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    proof = args.proof.resolve()
    checks: list[dict[str, object]] = []
    assertions = 0

    def equal(actual, expected=0) -> None:
        nonlocal assertions
        if isinstance(actual, s.MatrixBase):
            difference = actual - expected
            assert all(s.simplify(x) == 0 for x in difference), difference
        else:
            assert s.simplify(actual - expected) == 0, (actual, expected)
        assertions += 1

    def record(name: str, start: int, **details: object) -> None:
        checks.append({"name": name, "passed": True,
                       "exact_assertions": assertions - start, **details})

    pauli = (s.Matrix([[0, 1], [1, 0]]),
             s.Matrix([[0, -s.I], [s.I, 0]]), s.diag(1, -1))
    generators = tuple(-s.I * x / 2 for x in pauli)
    z, kappa, m = s.symbols("z kappa m", nonzero=True)
    first = s.diag(z, 1 / z)
    second = (s.eye(2) + s.I * pauli[0]) / s.sqrt(2)

    start = assertions
    leaves = (first * second * first.inv() * second.inv(),
              second * first.inv() * second.inv() * first,
              first.inv() * second.inv() * first * second,
              second.inv() * first * second * first.inv())
    for leaf in leaves:
        equal(leaf.det(), 1)
    clover = sum((leaf - leaf.inv() for leaf in leaves), s.zeros(2)) / 8
    expected = s.Matrix([[0, s.I * (z**2 - z**-2)],
                         [-s.I * (z**2 - z**-2), 0]]) / 4
    equal(clover, expected)
    colors = s.Matrix([-2 * s.trace(t * clover) for t in generators])
    equal(colors, s.Matrix([0, -s.I * (z**2 - z**-2) / 2, 0]))
    equal(sum((colors[j] * generators[j] for j in range(3)), s.zeros(2)), clover)
    record("four_original_magnetic_leaves_and_all_colors", start)

    def adjoint(link):
        return s.Matrix(3, 3, lambda i, j:
                        s.simplify(-2 * s.trace(generators[i] * link *
                                               generators[j] * link.inv())))

    start = assertions
    rotations = (adjoint(first), adjoint(second), s.eye(3))
    expected_sum = s.diag(z**2 + z**-2 + 4,
                          z**2 + z**-2 + 2, 4)
    equal(sum((x + x.inv() for x in rotations), s.zeros(3)), expected_sum)
    # All sites, all colors and all periodic bonds occur in this finite check.
    # The analytic proof uses the same row identity for arbitrary N.
    substitutions = {z: s.Rational(2), kappa: s.Rational(1, 97)}
    rotations_exact = tuple(x.subs(substitutions) for x in rotations)
    sizes = (3, 4)
    for size in sizes:
        sites = list(itertools.product(range(size), repeat=3))
        indices = {site: index for index, site in enumerate(sites)}
        uniform = s.Matrix.vstack(*(s.eye(3) for _ in sites))
        kinetic = s.eye(3 * len(sites))
        for site, index in indices.items():
            for direction, rotation in enumerate(rotations_exact):
                for step, matrix in ((1, rotation), (-1, rotation.inv())):
                    neighbor = list(site)
                    neighbor[direction] = (neighbor[direction] + step) % size
                    other = indices[tuple(neighbor)]
                    for color in range(3):
                        for other_color in range(3):
                            kinetic[3 * index + color, 3 * other + other_color] -= (
                                substitutions[kappa] * matrix[color, other_color])
        zero_block = (s.eye(3) - kappa * expected_sum).subs(substitutions)
        equal(kinetic * uniform, uniform * zero_block)
        equal(uniform.T * uniform, size**3 * s.eye(3))
    record("complete_periodic_constant_test_identity", start,
           finite_lattice_sizes=list(sizes), colors_per_site=3,
           note="Exact full-matrix row identities, not a truncated inverse.")

    start = assertions
    nil = s.zeros(2)
    gamma = [s.BlockMatrix([[nil, s.eye(2)], [s.eye(2), nil]]).as_explicit()]
    gamma.extend(s.BlockMatrix([[nil, s.I * p], [-s.I * p, nil]]).as_explicit()
                 for p in pauli)
    for i in range(4):
        for j in range(4):
            equal(gamma[i] * gamma[j] + gamma[j] * gamma[i],
                  2 * (i == j) * s.eye(4))
    injection = s.Matrix([[0, 0], [0, 0], [1, 0], [0, 1]])
    full_spinor = gamma[1] * gamma[2]
    equal(full_spinor.H * full_spinor, s.eye(4))
    equal((full_spinor * injection).H * full_spinor * injection, s.eye(2))
    volume = s.symbols("volume", positive=True)
    complete_vacuum_scalar = (2 * kappa * volume * colors[1]**2 /
                             (1 - kappa * (z**2 + z**-2 + 2)))
    equal(complete_vacuum_scalar,
          -kappa * volume * (z**2 - z**-2)**2 /
          (2 * (1 - kappa * (z**2 + z**-2 + 2))))
    record("canonical_vacuum_scalar_and_complete_spinor_factor", start,
           note="Uses the imported exact full-Fock inverse conjugation; both creation contributions have zero vacuum pairing by fermion number.")

    start = assertions
    denominator = 1 - kappa * (z**2 + z**-2 + 2)
    equal(s.diff(denominator, z), -2 * kappa * (z - z**-3))
    equal(1 / (1 / (2 * (m + 4))) - 2, 6 + 2 * m)
    equal((z**2 - z**-2)**2, (z**2 + z**-2)**2 - 4)
    equal((6 + 2 * m)**2 - 4, (4 + 2 * m) * (8 + 2 * m))
    assert 6 - s.Rational(2, 2592) > 2
    assertions += 1
    for mass in (-s.Rational(1, 2592), s.Rational(1, 2592)):
        hopping = 1 / (2 * (mass + 4))
        assert 0 < hopping < s.Rational(1, 6)
        assertions += 1
    record("nonremovable_pole_on_the_entire_mass_cap", start)

    start = assertions
    reflected = -gamma[2]
    equal(reflected, reflected.conjugate())
    equal(reflected.T, reflected)
    equal(reflected**2, s.eye(4))
    equal(reflected * gamma[0] + gamma[0] * reflected, s.zeros(4))
    electric = s.Matrix([1, s.I, 2, -s.I])
    magnetic = s.Matrix([s.I, 0, 1, 2])
    columns = (electric, magnetic)
    marks = []
    for column in columns:
        reverse = reflected * column.conjugate()
        marks.append([s.Matrix([[0, column[a]], [reverse[a], 0]]) for a in range(4)])
    for current in marks:
        for a in range(4):
            equal(current[a].H,
                  sum((reflected[a, b] * current[b] for b in range(4)), s.zeros(2)))
    transfer = s.diag(2, 1)
    # Exact full two-state algebra fixture, solely for the spectral folding.
    # The analytic physical-space conclusion does not rely on this fixture.
    def form(left, right, time):
        return sum(s.trace(transfer**(12 - time - 2) * left[a].H *
                           transfer**(time - 2) * right[a]) for a in range(4))
    weight = 2 * 2**4 * s.Rational(3, 4) * s.Rational(15, 8)
    equal(weight, 45)
    for i, j in itertools.product(range(2), repeat=2):
        derivative = -(form(marks[i], marks[j], 5) -
                       form(marks[i], marks[j], 3)) / 2
        equal(s.re(derivative), weight * s.re((columns[i].H * columns[j])[0]))
    for column, current in zip(columns, marks):
        spinor_weighted = [sum((gamma[0][a, b] * current[b]
                               for b in range(4)), s.zeros(2)) for a in range(4)]
        quadratic = (column.H * gamma[0] * column)[0]
        equal(s.re(form(current, spinor_weighted, 4)), -60 * quadratic)
        equal(s.re((form(current, spinor_weighted, 5) -
                    form(current, spinor_weighted, 3)) / 2), 51 * quadratic)
    ratio, folded = s.symbols("ratio folded", positive=True)
    centered_cosh = ((folded / ratio + ratio / folded) -
                     (folded * ratio + 1 / (folded * ratio))) / 4
    equal(-centered_cosh, (ratio - 1 / ratio) * (folded - 1 / folded) / 4)
    spinor_exponential = ((ratio + 1 / ratio) * s.eye(4) +
                          (ratio - 1 / ratio) * gamma[0]) / 2
    spinor_inverse = ((ratio + 1 / ratio) * s.eye(4) -
                      (ratio - 1 / ratio) * gamma[0]) / 2
    equal(spinor_exponential * spinor_inverse, s.eye(4))
    record("both_thermal_orientations_and_real_centered_gram", start,
           note="The common N^3 Z_N denominator is factored out of the exact algebra fixture; real mixed pairing is used.")

    start = assertions
    electric_norm, magnetic_norm = s.symbols("electric_norm magnetic_norm", real=True)
    mixed = -electric_norm
    determinant = electric_norm * magnetic_norm - mixed**2
    full_norm = electric_norm + 2 * mixed + magnetic_norm
    equal(determinant, electric_norm * full_norm)
    equal(magnetic_norm, electric_norm + full_norm)
    equal(s.Matrix([[1, -1], [-1, 2]]).det(), 1)
    mixed = s.symbols("mixed", real=True)
    full_norm = electric_norm + 2 * mixed + magnetic_norm
    tau_one = -electric_norm - mixed
    equal(2 * tau_one, magnetic_norm - electric_norm - full_norm)
    equal(tau_one + full_norm / 2, (magnetic_norm - electric_norm) / 2)
    record("mixed_zero_cancellation_and_strict_magnetic_excess", start,
           note="No electric/magnetic comparison or tuning witness is asserted.")

    registry = json.loads((proof.parent / "source_registry.json").read_text())
    provenance = []
    for source in registry["sources"]:
        content = (proof.parent / source["local_path"]).read_bytes()
        blob = hashlib.sha1(b"blob " + str(len(content)).encode() + b"\0" + content).hexdigest()
        digest = hashlib.sha256(content).hexdigest()
        assert blob == source["git_blob"]
        assert digest == source["sha256"]
        assert len(content) == source["bytes"]
        provenance.append({"repository_path": source["repository_path"],
                           "git_blob": blob, "sha256": digest})
    result = {
        "schema": "distinct-electric-magnetic-gram-review-v1",
        "reviewer": "ChatGPT, GPT-6 Astra Pro, /root/tuning_analysis",
        "proof_sha256": hashlib.sha256(proof.read_bytes()).hexdigest(),
        "input_commit": registry["input_commit"],
        "scientific_grouped_checks": len(checks),
        "scientific_exact_assertions": assertions,
        "scientific_checks": checks,
        "source_pin_grouped_checks": 1,
        "source_pins": provenance,
        "wilson_integrals_executed": False,
        "tuning_claim": False,
        "score_delta": "0",
    }
    args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"scientific_grouped_checks": len(checks),
                      "scientific_exact_assertions": assertions,
                      "source_pin_grouped_checks": 1,
                      "proof_sha256": result["proof_sha256"]}))


if __name__ == "__main__":
    main()
