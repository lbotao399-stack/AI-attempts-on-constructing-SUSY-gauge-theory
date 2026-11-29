#!/usr/bin/env python3
"""Exact finite algebra checks of the source-frame transport identities.

The proof is in full_transfer_source_frame.md. This check uses every
occupation of six canonical modes and two auxiliary gauge coordinates
to detect ordering/contact mistakes. It does not evaluate a Wilson
integral, select original gauge representations, or approximate a
physical current. All arithmetic is rational and exact.
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path

from sympy import Rational, SparseMatrix, diag, eye, kronecker_product


BASE = Path(__file__).resolve().parent


def annihilator(row: int) -> SparseMatrix:
    entries = {}
    for occupation in range(64):
        if occupation & (1 << row):
            sign = (-1) ** ((occupation & ((1 << row) - 1)).bit_count())
            entries[(occupation ^ (1 << row), occupation)] = sign
    return SparseMatrix(64, 64, entries)


def canonical_density(b, pairings, rows):
    pairing = SparseMatrix(eye(64))
    inverse_pairing = SparseMatrix(eye(64))
    for index, value in enumerate(pairings):
        pair = rows[2 * index] * rows[2 * index + 1]
        pairing = pairing * (eye(64) - value * pair)
        inverse_pairing = inverse_pairing * (eye(64) + value * pair)
    diagonal = SparseMatrix(diag(*[b ** (6 - n.bit_count()) for n in range(64)]))
    inverse_diagonal = SparseMatrix(diag(*[b ** (n.bit_count() - 6) for n in range(64)]))
    density = pairing * diagonal * pairing.T
    inverse = inverse_pairing.T * inverse_diagonal * inverse_pairing
    assert density * inverse == eye(64)
    return SparseMatrix(density), SparseMatrix(inverse)


def check_inputs():
    registry = json.loads((BASE / "source_registry.json").read_text())
    for item in registry["inputs"]:
        data = (BASE / item["local_filename"]).read_bytes()
        assert len(data) == item["bytes"]
        assert hashlib.sha256(data).hexdigest() == item["sha256"]
        assert hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest() == item["git_blob_sha1"]
    return len(registry["inputs"])


def main():
    verified_inputs = check_inputs()
    rows = [annihilator(r) for r in range(6)]
    for r in range(6):
        for s in range(6):
            assert rows[r] * rows[s] + rows[s] * rows[r] == SparseMatrix(64, 64, {})
            assert rows[r] * rows[s].T + rows[s].T * rows[r] == (1 if r == s else 0) * eye(64)

    parameters = [
        (Rational(2), (Rational(1, 2), Rational(1, 3), Rational(1, 5))),
        (Rational(3), (Rational(-1, 3), Rational(2, 5), Rational(1, 7))),
    ]
    densities = [canonical_density(b, pairings, rows) for b, pairings in parameters]
    fixed_contacts = 0
    for (b, _), (density, inverse) in zip(parameters, densities):
        for r in range(6):
            for s in range(6):
                contact = rows[r] * density * rows[s].T + density * rows[s].T * inverse * rows[r] * density
                assert contact == ((density / b) if r == s else SparseMatrix(64, 64, {}))
                fixed_contacts += 1

    kinetic_half = SparseMatrix(kronecker_product(SparseMatrix([[2, 1], [1, 2]]) / 3, eye(64)))
    kinetic_inverse_half = SparseMatrix(kronecker_product(SparseMatrix([[2, -1], [-1, 2]]), eye(64)))
    density_multiplier = SparseMatrix(diag(densities[0][0], 2 * densities[1][0]))
    inverse_multiplier = SparseMatrix(diag(densities[0][1], densities[1][1] / 2))
    transfer = SparseMatrix(kinetic_half * density_multiplier * kinetic_half)
    inverse_transfer = SparseMatrix(kinetic_inverse_half * inverse_multiplier * kinetic_inverse_half)
    assert transfer * inverse_transfer == eye(128)
    assert kinetic_half * density_multiplier != density_multiplier * kinetic_half
    transferred_contact = kinetic_half * diag(densities[0][0] / 2, 2 * densities[1][0] / 3) * kinetic_half
    full_rows = [SparseMatrix(kronecker_product(eye(2), row)) for row in rows]
    transferred_contacts = 0
    for r, s in [(r, r) for r in range(6)] + [(0, 1), (1, 0), (0, 2), (4, 5)]:
        contact = full_rows[r] * transfer * full_rows[s].T + transfer * full_rows[s].T * inverse_transfer * full_rows[r] * transfer
        assert contact == (transferred_contact if r == s else SparseMatrix(128, 128, {}))
        transferred_contacts += 1

    # Gauge-dependent multiplier coefficients must stay inside the
    # source congruence. The transported contact is not the bare row.
    coefficient = SparseMatrix(kronecker_product(diag(2, -3), eye(64)))
    source = kinetic_half * coefficient * full_rows[0] * density_multiplier * kinetic_half
    contact = source * inverse_transfer * source.T + source.T * inverse_transfer * source
    expected = kinetic_half * coefficient ** 2 * diag(densities[0][0] / 2, 2 * densities[1][0] / 3) * kinetic_half
    assert contact == expected

    report = {
        "input_commit": "5e49efec45e599cbc7fc8d06a092b9505f2b8b79",
        "exact_arithmetic": "rational",
        "scientific_check_groups_passed": 2,
        "verified_input_blobs": verified_inputs,
        "groups": [
            {"name": "complete_six_mode_canonical_source_contacts", "occupations": 64, "fixed_density_contact_identities": fixed_contacts, "passed": True},
            {"name": "noncommuting_full_transfer_and_gauge_dependent_source_contacts", "auxiliary_gauge_coordinates": 2, "occupations_per_coordinate": 64, "transferred_contact_identities": transferred_contacts, "gauge_dependent_contact_identity": True, "passed": True},
        ],
        "full_interacting_N36_integral_executed": False,
        "physical_current_relative_comparison_proved": False,
        "new_credit_claimed": "0",
    }
    (BASE / "source_frame_checks.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
