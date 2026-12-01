#!/usr/bin/env python3
"""Read-only exact reproduction of the pinned November six-mass fit.

One primary arithmetic group retains all six fitted masses and all thirty
ordered off-diagonal channels. External source bytes are verified by the
aggregate gate in separately pinned checkouts, not redistributed here.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path

import sympy as sp

HERE = Path(__file__).resolve().parent
REGISTRY_SHA256 = "85122daf8f4d094ad720135c6f137f86f540077b3878927c4668014d1dc75cc7"
FORMAL_REPOSITORY = "yang-mills-group/OpenAI-QCD-20261104"
FORMAL_COMMIT = "53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7"
AUDIT_REPOSITORY = "yang-mills-group/QCD"
AUDIT_COMMIT = "9b2971888b9d525431bdb398ae2cb3ac33bf28e5"


def binding(path):
    data = Path(path).read_bytes()
    return {
        "bytes": len(data),
        "sha256": hashlib.sha256(data).hexdigest(),
        "git_blob_sha": hashlib.sha1(
            b"blob " + str(len(data)).encode() + b"\0" + data
        ).hexdigest(),
    }


def equal(left, right=0):
    if isinstance(left, sp.MatrixBase):
        if right == 0:
            right = sp.zeros(*left.shape)
        assert left.shape == right.shape
        assert all(sp.cancel(value) == 0 for value in left - right)
    else:
        assert sp.cancel(sp.expand(left - right)) == 0


def registered_sources():
    path = HERE / "inputs/retrieved_pins.json"
    assert binding(path)["sha256"] == REGISTRY_SHA256
    registry = json.loads(path.read_text())
    assert registry["schema"] == 1
    assert registry["completion_credit"] == "0"
    assert registry["external_full_source_files_are_not_redistributed"] is True
    sources = registry["sources"]
    assert len(sources) == 14
    assert len({(item["repository"], item["original_path"]) for item in sources}) == 14
    counts = {FORMAL_REPOSITORY: 0, AUDIT_REPOSITORY: 0}
    for item in sources:
        expected_commit = {
            FORMAL_REPOSITORY: FORMAL_COMMIT,
            AUDIT_REPOSITORY: AUDIT_COMMIT,
        }[item["repository"]]
        assert item["commit"] == expected_commit
        assert item["bytes"] > 0
        assert len(item["git_blob"]) == 40
        assert len(item["sha256"]) == 64
        assert not Path(item["original_path"]).is_absolute()
        assert ".." not in Path(item["original_path"]).parts
        counts[item["repository"]] += 1
    assert counts == {FORMAL_REPOSITORY: 13, AUDIT_REPOSITORY: 1}
    return sources


def complete_six_flavor_fit():
    ordered = tuple((i, j) for i in range(6) for j in range(6) if i != j)
    unordered = tuple((i, j) for i in range(6) for j in range(i + 1, 6))
    assert len(ordered) == 30 and len(unordered) == 15

    # Build the complete thirty-term loss directly from its original
    # coefficients. Every row contains both masses of that ordered pair.
    design = sp.Matrix(30, 6, lambda row, column:
                       int(column in ordered[row]))
    gram = design.T * design
    equal(gram, 8 * sp.eye(6) + 2 * sp.ones(6))
    equal(gram.inv(), sp.eye(6) / 8 - sp.ones(6) / 80)
    assert gram.det() == 655360
    fitted = gram.inv() * design.T
    equal(fitted * design, sp.eye(6))
    equal(design.T * (sp.eye(30) - design * fitted))

    values = sp.Matrix(sp.symbols("b0:30", real=True))
    perturbation = sp.Matrix(sp.symbols("p0:6", real=True))
    residual = values - design * fitted * values
    moved = residual - design * perturbation
    equal(moved.dot(moved) - residual.dot(residual),
          8 * perturbation.dot(perturbation)
          + 2 * sum(perturbation)**2)

    # Exact source exchange symmetry identifies the values of two
    # orientations without removing either row of the thirty-term loss.
    symmetry = sp.Matrix(30, 15, lambda row, column:
                         int(tuple(sorted(ordered[row])) == unordered[column]))
    for column in range(15):
        assert sum(symmetry[:, column]) == 2
    symmetric_fit = fitted * symmetry
    source_formula = sp.Matrix(6, 15, lambda i, column:
                               sp.Rational(1, 5) if i in unordered[column]
                               else -sp.Rational(1, 20))
    equal(symmetric_fit, source_formula)
    for i in range(6):
        equal(sum(abs(value) for value in fitted[i, :]), sp.Rational(3, 2))
        equal(sum(abs(value) for value in symmetric_fit[i, :]), sp.Rational(3, 2))

    reference = sp.Matrix(sp.symbols("u0:6", real=True))
    equal(fitted * design * reference, reference)
    for pair_index, (i, j) in enumerate(unordered):
        pair_sum = symmetric_fit[i, :] + symmetric_fit[j, :]
        pair_difference = symmetric_fit[i, :] - symmetric_fit[j, :]
        pair_residual = -pair_sum
        pair_residual[pair_index] += 1
        equal(sum(abs(value) for value in pair_sum), sp.Rational(11, 5))
        equal(sum(abs(value) for value in pair_difference), 2)
        equal(sum(abs(value) for value in pair_residual), sp.Rational(12, 5))
        categories = [0, 0, 0, 0]
        for column, pair in enumerate(unordered):
            if pair == (i, j):
                expected = (sp.Rational(2, 5), sp.Rational(3, 5), 0)
                category = 0
            elif i in pair:
                expected = (sp.Rational(3, 20), -sp.Rational(3, 20), sp.Rational(1, 4))
                category = 1
            elif j in pair:
                expected = (sp.Rational(3, 20), -sp.Rational(3, 20), -sp.Rational(1, 4))
                category = 2
            else:
                expected = (-sp.Rational(1, 10), sp.Rational(1, 10), 0)
                category = 3
            equal(pair_sum[column], expected[0])
            equal(pair_residual[column], expected[1])
            equal(pair_difference[column], expected[2])
            categories[category] += 1
        assert categories == [1, 4, 4, 6]

    # In units of the original strictly positive common margin:
    # every reference mass is >=1, and every unequal mass gap is >=1.
    error = sp.Rational(1, 100)
    mass_floor = 1 - sp.Rational(3, 2) * error
    sum_floor = 3 - sp.Rational(11, 5) * error
    difference_floor = 1 - 2 * error
    axial_residual = sp.Rational(12, 5) * error
    vector_residual = 3 * error
    equal(mass_floor, sp.Rational(197, 200))
    equal(sum_floor, sp.Rational(1489, 500))
    equal(difference_floor, sp.Rational(49, 50))
    assert min(mass_floor, sum_floor, difference_floor) > 0
    equal(axial_residual / sum_floor, sp.Rational(12, 1489))
    equal(vector_residual / difference_floor, sp.Rational(3, 98))

    # The single-flavor off-diagonal fit is empty, so this fitting
    # theorem cannot be instantiated as a one-Majorana construction.
    one_flavor_design = sp.zeros(0, 1)
    equal(one_flavor_design.T * one_flavor_design, sp.zeros(1))
    assert one_flavor_design.rank() == 0

    # The internal shooting target zero meets the literal |theta|<1
    # hypothesis. This makes no assertion about its physical mass.
    assert abs(sp.Integer(0)) < 1
    terminal_range = sp.symbols("terminal_range", real=True)
    equal(terminal_range * 0, 0)

    # Keep each of the original independent products before cancelling
    # their common scalar normalization. No physical source is fitted.
    s1, s2, c1, c2, t1, t2 = sp.symbols("s1 s2 c1 c2 t1 t2")
    partition = sp.symbols("partition", nonzero=True)
    numerator = s2 * t1 - s1 * t2
    determinant = c1 * t2 - c2 * t1
    equal((s2 / partition) * (t1 / partition)
          - (s1 / partition) * (t2 / partition),
          numerator / partition**2)
    equal((c1 / partition) * (t2 / partition)
          - (c2 / partition) * (t1 / partition),
          determinant / partition**2)
    equal(sp.cancel((numerator / partition**2)
                    / (determinant / partition**2)), numerator / determinant)

    return {
        "name": "complete_pinned_six_flavor_calibration_arithmetic",
        "status": "PASS",
        "fitted_flavors": 6,
        "ordered_off_diagonal_channels": 30,
        "source_exchange_symmetric_pair_values": 15,
        "full_loss_gram_determinant": 655360,
        "exact_loss_difference": "8*sum(p_i^2)+2*(sum(p_i))^2",
        "individual_mass_error_coefficient": "3/2",
        "pair_sum_error_coefficient": "11/5",
        "pair_difference_error_coefficient": "2",
        "axial_fit_residual_coefficient": "12/5",
        "positive_margin_mass_floor_factor": "197/200",
        "positive_margin_pair_sum_floor_factor": "1489/500",
        "positive_margin_pair_difference_floor_factor": "49/50",
        "pseudoscalar_factor_error_bound": "12/1489",
        "scalar_factor_error_bound": "3/98",
        "one_flavor_off_diagonal_design_rank": 0,
        "zero_internal_shooting_target_admissible": True,
        "original_partition_cancels_from_ward_ratio": True,
    }


def report():
    sources = registered_sources()
    return {
        "schema": 1,
        "status": "PASS",
        "primary_method_group_count": 1,
        "primary_method_groups": [complete_six_flavor_fit()],
        "registered_external_sources": sources,
        "external_source_bytes_checked_by_this_program": False,
        "external_source_bytes_checked_by": "separate immutable-checkout aggregate gate",
        "lean_build_replayed": False,
        "original_interacting_haar_integral_evaluated": False,
        "zero_internal_mass_identified_with_original_physical_mass": False,
        "original_majorana_massless_residual_established": False,
        "completion_credit": "0",
        "reviewed_score": "1012/25",
        "artifacts": {
            name: binding(HERE / name)
            for name in (
                "fixed_reference_mass_calibration_transfer_audit.md",
                "inputs/retrieved_pins.json",
                Path(__file__).name,
            )
        },
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check-receipt", type=Path)
    args = parser.parse_args()
    encoded = (json.dumps(report(), indent=2, sort_keys=True) + "\n").encode()
    if args.check_receipt:
        assert args.check_receipt.read_bytes() == encoded, "receipt bytes differ"
        print("PASS: complete six-flavor arithmetic; original physical mass transfer remains open.")
    else:
        print(encoded.decode(), end="")


if __name__ == "__main__":
    main()
