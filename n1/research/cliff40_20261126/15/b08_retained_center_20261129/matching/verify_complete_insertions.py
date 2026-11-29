#!/usr/bin/env python3
"""Exact audits for the sibling match and common-center Ward remainder.

This verifies finite algebra and pinned bytes. It does not compute a
retained physical gauge integral or reprove either analytic rate theorem.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import re

import sympy as sp


def git_blob(data: bytes) -> str:
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def equation(text: str, number: int) -> str:
    stop = text.index("\\tag{" + str(number) + "}")
    start = text.rfind("\\[", 0, stop)
    assert start >= 0
    return re.sub(r"\s+", "", text[start + 2:stop]).replace("\\!", "")


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--repository", type=Path, required=True)
    parser.add_argument("--sibling-input", type=Path, required=True)
    parser.add_argument("--check", action="store_true", help="Compare the existing receipt without writing.")
    parser.add_argument("--output", type=Path, help="Write or compare a separately named receipt.")
    args = parser.parse_args()
    prefix = "n1/research/cliff40_20261126/15/"
    original_specs = [
        (
            "b08_joint_haar_block_20261129/comparison/physical_orbit_covariance_and_residual.md",
            "f331e16320ec2ad11cfdeb0b0984b8ab3170aa95",
        ),
        (
            "b08_ordered_current_20261129/physical/inputs/current_and_ward.md",
            "05529a8a27a14f7d99d927dc5f1daac5a51e85f5",
        ),
        (
            "b08_ordered_current_20261129/physical/inputs/original_condition.md",
            "9212e1c3d7c4a84b014ac84a0318f58ddcfa21ba",
        ),
    ]
    sibling_specs = [
        ("full_force_current_inventory.md", "b4db1d52df6e548323c297822e0da14dc61b6e75"),
        ("complete_electric_column_and_cut_rate.md", "74570bae2ad43c1da0534d66a37d6ba618213dcd"),
        ("inputs/pr207/sparse_center_current.md", "1910e533dd381b24580a6d67cfbd685221c88a4d"),
        ("inputs/pr207/sharper_current_window.md", "53e61f4dc758faab063f02ca8b7f572e62cad06a"),
    ]
    sources = []
    contents: dict[str, str] = {}
    for relative, expected in original_specs:
        data = (args.repository / prefix / relative).read_bytes()
        assert git_blob(data) == expected, relative
        contents[relative] = data.decode()
        sources.append({
            "source_commit": "673c63e3422c158c5b1def06541a77e08d8e5579",
            "source_path": prefix + relative,
            "git_blob": expected,
            "sha256": hashlib.sha256(data).hexdigest(),
            "bytes": len(data),
        })
    for relative, expected in sibling_specs:
        data = (args.sibling_input / relative).read_bytes()
        assert git_blob(data) == expected, relative
        contents[relative] = data.decode()
        sources.append({
            "source_commit": "c9db87beb60f435f279905616445aeb4fd897132",
            "source_path": prefix + "b08_canonical_current_20261130/" + relative,
            "git_blob": expected,
            "sha256": hashlib.sha256(data).hexdigest(),
            "bytes": len(data),
        })

    original = contents[original_specs[0][0]]
    sibling = contents["full_force_current_inventory.md"]
    assert equation(original, 1) == equation(sibling, 2)
    assert equation(original, 2).removesuffix(">0.") == equation(sibling, 1).removesuffix(".")
    source_digest = hashlib.sha256(equation(original, 1).encode()).hexdigest()
    groups = [{
        "name": "literal_linked_source_and_original_current",
        "passed": True,
        "matched_source_tokens_sha256": source_digest,
        "scope": "Exact displayed source and two-arc full-current denominator; not a physical integral.",
    }]

    assert 3 * 3 * 4 * 4 * Fraction(1, 2) == 72
    assert 72 + 72 + 36 == 180
    assert 16 * 180 * 144 == 414720
    assert 16 * 72 * 144 == 165888
    assert 16 * 144 * 144 == 331776
    assert 3 * Fraction(6 + 4, 2) == 15
    assert 15 * 414720 == 6220800
    assert Fraction(1, 2) * 2 * 12**2 == 144
    assert 3 * 6220800 == 18662400
    assert Fraction(3, 2) * (165888 + 331776) == 746496
    assert 144 * 6220800 == 895795200
    rates = {
        "force_2N_over_full_current": 4 - Fraction(7, 2) * 2,
        "force_3N_over_full_current": 4 - Fraction(7, 2) * 3,
        "two_history_3N_over_current_squared": 2 * 4 - Fraction(7, 2) * 3,
        "restricted_ward_product_3N_over_current_squared": 2 * 4 - Fraction(7, 2) * 3,
    }
    assert tuple(rates.values()) == (Fraction(-3), Fraction(-13, 2), Fraction(-5, 2), Fraction(-5, 2))
    groups.append({
        "name": "coefficient_counts_and_common_center_rates",
        "passed": True,
        "rates": {name: str(value) for name, value in rates.items()},
        "scope": "Exact finite arithmetic conditional on pinned analytic source/cofactor/current estimates.",
    })

    linked, magnetic, full_current, ratio = sp.symbols("linked magnetic full_current ratio")
    force = -sp.Rational(15, 2) * linked + sp.Rational(3, 2) * (full_current - ratio * magnetic)
    residual = force + sp.Rational(3, 2) * ratio * magnetic - sp.Rational(3, 2) * full_current
    assert sp.expand(linked + sp.Rational(2, 15) * residual) == 0
    groups.append({
        "name": "signed_force_and_magnetic_current_completion",
        "passed": True,
        "coefficient": "-2/15",
        "scope": "Checks the signed completion from the full-domain two-eigenvalue Ward identity.",
    })

    s1, s2, t1, t2, c1, c2, b1, b2, mass = sp.symbols("s1 s2 t1 t2 c1 c2 b1 b2 mass")
    sr1, sr2, tr1, tr2, cr1, cr2, br1, br2 = sp.symbols("sr1 sr2 tr1 tr2 cr1 cr2 br1 br2")
    numerator = s2 * t1 - s1 * t2
    retained_numerator = sr2 * tr1 - sr1 * tr2
    determinant = c1 * t2 - c2 * t1
    retained_determinant = cr1 * tr2 - cr2 * tr1
    numerator_omission = (s2 - sr2) * t1 + sr2 * (t1 - tr1) - (s1 - sr1) * t2 - sr1 * (t2 - tr2)
    determinant_omission = (c1 - cr1) * t2 + cr1 * (t2 - tr2) - (c2 - cr2) * t1 - cr2 * (t1 - tr1)
    assert sp.expand(numerator - retained_numerator - numerator_omission) == 0
    assert sp.expand(determinant - retained_determinant - determinant_omission) == 0
    assert sp.expand((sr1 + br1 + mass * cr1) + ((s1 - sr1) + (b1 - br1) + mass * (c1 - cr1)) - (s1 + b1 + mass * c1)) == 0
    retained_defect = (sr2 + br2 + mass * cr2) * tr1 - (sr1 + br1 + mass * cr1) * tr2
    assert sp.expand(retained_numerator - (br1 * tr2 - br2 * tr1 + mass * retained_determinant) - retained_defect) == 0
    # This expression is not identically zero on a restricted domain.
    assert sp.Poly(retained_defect, sr1, sr2, tr1, tr2, cr1, cr2, br1, br2, mass) != 0
    z, zr = sp.symbols("z zr", nonzero=True)
    assert sp.cancel(numerator / z**2 - retained_numerator / zr**2 - numerator_omission / z**2 - retained_numerator * (zr**2 - z**2) / (z**2 * zr**2)) == 0
    # A signed two-point fixture rejects an invalid identification of the
    # independent histories. It is not a lattice model or asymptotic result.
    signed_weights = (2, -1)
    c1_values, c2_values = (1, 1), (0, 1)
    t1_values, t2_values = (0, 1), (0, 1)
    independent_history_value = sum(
        signed_weights[i] * signed_weights[j]
        * (c1_values[i] * t2_values[j] - c2_values[i] * t1_values[j])
        for i in range(2) for j in range(2)
    )
    diagonal_history_value = sum(
        signed_weights[i]
        * (c1_values[i] * t2_values[i] - c2_values[i] * t1_values[i])
        for i in range(2)
    )
    assert sum(signed_weights) == 1
    assert independent_history_value == -2
    assert diagonal_history_value == 0
    groups.append({
        "name": "independent_history_products_and_restricted_ward_defect",
        "passed": True,
        "signed_fixture_independent_value": independent_history_value,
        "signed_fixture_invalid_diagonal_value": diagonal_history_value,
        "scope": "Exact ordered-product telescoping, signed vacuum normalization and nonzero restricted Ward defect.",
    })

    receipt = {
        "schema": 1,
        "author": "/root/center_source_match",
        "input_primary_commit": "222f2573eea286cfd93775789f1a290222240bed",
        "input_sibling_commit": "c9db87beb60f435f279905616445aeb4fd897132",
        "sources": sources,
        "groups": groups,
        "passed": all(group["passed"] for group in groups),
        "physical_integral_evaluated": False,
        "new_scored_leaf": None,
    }
    output = args.output or Path(__file__).with_name("complete_insertions_checks.json")
    serialized = json.dumps(receipt, indent=2, sort_keys=True) + "\n"
    if args.check:
        assert output.read_text() == serialized, "Existing receipt differs from exact replay."
    else:
        output.write_text(serialized)
    print(json.dumps({"passed": True, "exact_check_groups": len(groups), "receipt": output.name, "read_only_replay": args.check}, sort_keys=True))


if __name__ == "__main__":
    main()
