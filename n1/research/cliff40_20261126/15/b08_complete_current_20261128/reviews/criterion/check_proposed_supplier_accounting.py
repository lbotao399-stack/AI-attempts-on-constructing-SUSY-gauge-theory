#!/usr/bin/env python3
"""Independent, read-only criterion-preservation and rational-accounting review.

Only the requested output receipt is written. Hypothetical status changes remain
in memory. This checker neither publishes evidence nor approves implementation.
"""

from __future__ import annotations

import argparse
import copy
from fractions import Fraction
import hashlib
import json
from pathlib import Path


EXPECTED_COMMIT = "a539cdbd386742764ec36ba1e963eb8bededdca7"
EXPECTED_TREE = "b35ef6f10718326a06236506beaf14146032525e"
FROZEN_SCOPE = {
    "target4050-scope/proposed_current_supplier_refinement.json":
        "5451b242455aaabb6ce2278a15c2073754656f4fc0e49ee70558b3b4820c37c8",
    "target4050-scope/actual_current_supplier_scope_audit.md":
        "5eea17ed91080872cca26fe878b40315f8cc97ad188d4115a406683f9bbde418",
    "target4050-scope/scope_review_receipt.json":
        "a824d5cc465d0329c9e31a628ccc23739ab2c9fce42e5c3835c1e3df77c062bd",
    "target4050-scope/source_snapshot.json":
        "a2a373b453be891a8420dfc61adceb715927c47cb16c4a5ed77ca5d17d7ecf2b",
}
MATH_PATHS = {
    "proof_sha256":
        "target4050-propagation/actual_current_logarithmic_normalization.md",
    "corrected_anchor_sha256":
        "target4050-sign/anchor_attempt/complete_electric_commutator_anchor.md",
    "smoothing_sha256":
        "target4050-admissibility/upper_bounds/complete_current_smoothing_upper_bounds.md",
    "review_sha256":
        "target4050-differential/anchor_review/distinct_actual_current_normalization_review.md",
    "review_receipt_sha256":
        "target4050-differential/anchor_review/distinct_actual_current_normalization_review_receipt.json",
}


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def read_json(path):
    return json.loads(path.read_text(), parse_float=Fraction)


def b08_3(ledger):
    parent = next(item for item in ledger["milestones"] if item["id"] == "B08")
    return next(item for item in parent["credit_parts"] if item["id"] == "B08.3")


def child_map(parent):
    return {item["id"]: item for item in parent["credit_parts"]}


def leaves(ledger):
    found = []

    def visit(item, weight):
        parts = item.get("credit_parts")
        if not parts:
            found.append((item, weight))
            return
        weights = [
            Fraction(part["credit_units"], item["credit_divisor"]) for part in parts
        ]
        assert all(weight > 0 for weight in weights)
        assert sum(weights, Fraction(0)) == weight
        for part, child_weight in zip(parts, weights):
            visit(part, child_weight)

    for item in ledger["milestones"]:
        visit(item, Fraction(item["weight"]))
    return found


def scores(ledger):
    atoms = leaves(ledger)
    return {
        route["id"]: sum(
            (
                weight
                for item, weight in atoms
                if item["routes"][route["id"]]["status"] == "complete"
            ),
            Fraction(0),
        )
        for route in ledger["routes"]
    }


def rational_strings(mapping):
    return {name: str(value) for name, value in mapping.items()}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--workspace-root", type=Path, default=Path(__file__).resolve().parents[2]
    )
    parser.add_argument(
        "--output", type=Path,
        default=Path(__file__).with_name("independent_supplier_accounting_checks.json"),
    )
    args = parser.parse_args()
    root = args.workspace_root
    output = args.output.resolve()
    assert output.parent == Path(__file__).resolve().parent

    groups = []
    current_checks = 0

    def check(condition, description):
        nonlocal current_checks
        if not condition:
            raise AssertionError(description)
        current_checks += 1

    def group(name, details):
        nonlocal current_checks
        groups.append({
            "name": name,
            "passed": True,
            "internal_bookkeeping_assertions": current_checks,
            "details": details,
        })
        current_checks = 0

    before = {}
    for relative_path, expected in FROZEN_SCOPE.items():
        data = (root / relative_path).read_bytes()
        check(sha256(data) == expected, "Frozen scope bytes differ: " + relative_path)
        before[relative_path] = sha256(data)
    proposal = read_json(root / "target4050-scope/proposed_current_supplier_refinement.json")
    snapshot = read_json(root / "target4050-scope/source_snapshot.json")
    binding = read_json(root / "admissibility_delivery_tree_binding.json")
    check(binding["commit"] == EXPECTED_COMMIT, "Input commit differs")
    check(binding["tree"]["sha"] == EXPECTED_TREE, "Input tree differs")
    check(binding["tree"]["truncated"] is False, "Incomplete tree cannot bind sources")
    blobs = {
        item["path"]: item["sha"]
        for item in binding["tree"]["tree"] if item["type"] == "blob"
    }
    check(len(blobs) == snapshot["complete_input_blob_count"] == 2911,
          "Complete input blob inventory differs")
    for kind in ["pinned_inputs", "concurrent_frozen_inputs"]:
        for entry in snapshot[kind]:
            data = (root / entry["path"]).read_bytes()
            check(len(data) == entry["bytes"], "File length differs: " + entry["path"])
            check(sha256(data) == entry["sha256"], "SHA-256 differs: " + entry["path"])
            check(git_blob(data) == entry["git_blob_sha"], "Git blob differs: " + entry["path"])
            before[entry["path"]] = sha256(data)
            if kind == "pinned_inputs":
                check(entry["source_commit"] == EXPECTED_COMMIT, "Source commit differs")
                check(blobs[entry["repository_path"]] == entry["git_blob_sha"],
                      "Input-tree binding differs: " + entry["repository_path"])
    check(proposal["input_commit"] == snapshot["input_commit"] == EXPECTED_COMMIT,
          "Proposal/source commit differs")
    check(proposal["input_tree"] == snapshot["input_tree"] == EXPECTED_TREE,
          "Proposal/source tree differs")
    check(
        proposal["input_ledger_sha256"]
        == before["susy-live/n1/milestones/ledger.json"],
        "Proposal does not bind reviewed ledger",
    )
    for key, path in MATH_PATHS.items():
        check(proposal["mathematical_acceptance"][key] == sha256((root / path).read_bytes()),
              "Accepted mathematical evidence pin differs: " + key)
    group("frozen_provenance", {
        "frozen_scope_files": len(FROZEN_SCOPE),
        "tree_pinned_inputs": len(snapshot["pinned_inputs"]),
        "concurrent_frozen_inputs": len(snapshot["concurrent_frozen_inputs"]),
        "accepted_math_pins": len(MATH_PATHS),
        "complete_tree_blob_count": len(blobs),
    })

    ledger = read_json(root / "susy-live/n1/milestones/ledger.json")
    assessment = read_json(root / "susy-live/n1/milestones/assessment.json")
    parent = b08_3(ledger)
    old_children = child_map(parent)
    new_child = proposal["new_child"]
    for key, value in proposal["retained_parent_fields"].items():
        check(parent[key] == value, "Parent scientific field changed: " + key)
    check(parent["credit_divisor"] == proposal["credit_divisor"] == 100,
          "Child weight divisor changed")
    check(new_child["depends_on_parts"] == parent["depends_on_parts"],
          "New child changes parent dependencies")
    check(new_child["id"] == "B08.3.6" and new_child["credit_units"] == 2,
          "Unexpected new child or weight")
    check(all(record["status"] == "open" for record in new_child["routes"].values()),
          "Isolated proposal must not award a route")
    alternative = parent["credit_parts"][0]["acceptance"][-1]
    for item in parent["credit_parts"]:
        check(item["acceptance"][-1] == alternative,
              "Existing alternative discharge is not common")
    check(new_child["acceptance"][-1] == alternative,
          "New generic alternative is not exactly retained")
    check(new_child["route_acceptance"]["wilson_majorana"][-1] == alternative,
          "New Wilson alternative is not exactly retained")
    native_change = proposal["administrative_native_share_text_change"]
    for route in ["native_original", "native_corners"]:
        check(
            new_child["route_acceptance"][route][1:]
            == parent["acceptance"] + parent["route_acceptance"][route],
            "New native scientific clauses differ: " + route,
        )
        for item in parent["credit_parts"]:
            check(item["route_acceptance"][route][0] == native_change["old"],
                  "Native explanatory replacement is not exact")
    for identifier, units in proposal["retained_existing_complete_leaf_weights"].items():
        check(old_children[identifier]["credit_units"] == units == 1,
              "Prior completed weight differs")
        check(old_children[identifier]["routes"]["wilson_majorana"]["status"] == "complete",
              "Prior completed leaf status differs")
    for change in proposal["existing_weight_changes"]:
        item = old_children[change["id"]]
        check(item["credit_units"] == change["old_credit_units"] == 5,
              "Reallocated leaf's old weight differs")
        check(change["new_credit_units"] == 4, "Reallocated leaf's new weight differs")
        check(all(record["status"] == "open" for record in item["routes"].values()),
              "Reallocation changes an already earned award")
    check(old_children["B08.3.5"]["credit_units"]
          == proposal["retained_admissibility_remainder_units"] == 8,
          "Actual admissibility remainder loses weight")
    group("scientific_criterion_and_alternative_preservation", {
        "retained_parent_fields": list(proposal["retained_parent_fields"]),
        "native_scientific_clause_lists_checked": 2,
        "existing_native_administrative_sentences_checked": 10,
        "complete_alternative_discharge": "exactly identical",
        "prior_complete_leaf_units": {"B08.3.1": 1, "B08.3.2": 1},
        "actual_admissibility_remainder_units": 8,
        "isolated_proposal_routes": "all open",
    })

    simulated = copy.deepcopy(ledger)
    target = b08_3(simulated)
    target_children = child_map(target)
    for change in proposal["existing_weight_changes"]:
        target_children[change["id"]]["credit_units"] = change["new_credit_units"]
    for item in target["credit_parts"]:
        for route in ["native_original", "native_corners"]:
            item["route_acceptance"][route][0] = native_change["new"]
    target["credit_parts"].append(copy.deepcopy(new_child))
    target["credit_conjunction"] = proposal["new_parent_credit_conjunction"]
    simulated["map_version"] = proposal["proposed_map_version"]
    for identifier, old_item in old_children.items():
        expected = copy.deepcopy(old_item)
        for change in proposal["existing_weight_changes"]:
            if identifier == change["id"]:
                expected["credit_units"] = change["new_credit_units"]
        for route in ["native_original", "native_corners"]:
            expected["route_acceptance"][route][0] = native_change["new"]
        check(target_children[identifier] == expected,
              "Unpermitted old-child change: " + identifier)
        check(target_children[identifier]["routes"] == old_item["routes"],
              "Existing route evidence or statuses changed")
    check(simulated["categories"] == ledger["categories"], "Category budgets changed")
    restored = copy.deepcopy(simulated)
    restored_parent = b08_3(restored)
    check(restored_parent["credit_parts"].pop() == new_child,
          "New child was not appended exactly")
    restored_children = child_map(restored_parent)
    for change in proposal["existing_weight_changes"]:
        restored_children[change["id"]]["credit_units"] = change["old_credit_units"]
    for item in restored_parent["credit_parts"]:
        for route in ["native_original", "native_corners"]:
            item["route_acceptance"][route][0] = native_change["old"]
    restored_parent["credit_conjunction"] = parent["credit_conjunction"]
    restored["map_version"] = ledger["map_version"]
    check(restored == ledger, "Reversing permitted changes does not recover the whole ledger")
    group("complete_in_memory_change_reversal", {
        "changed_existing_weights": proposal["existing_weight_changes"],
        "native_administrative_sentence_changes": 10,
        "other_allowed_changes": ["one appended child", "parent conjunction", "map version"],
        "all_existing_route_evidence_status_objects": "identical",
        "all_other_ledger_data_after_reversal": "exactly identical",
        "canonical_writes": 0,
    })

    old_atoms = leaves(ledger)
    proposed_atoms = leaves(simulated)
    check(len(old_atoms) == assessment["atomic_gate_count"] == 85, "Old atom count differs")
    check(len(proposed_atoms) == proposal["accounting"]["new_atomic_gates"] == 86,
          "New atom count differs")
    check(sum((weight for _, weight in old_atoms), Fraction(0)) == 100,
          "Old weights do not sum to 100")
    check(sum((weight for _, weight in proposed_atoms), Fraction(0)) == 100,
          "Proposed weights do not sum to 100")
    check(len(ledger["milestones"]) == len(simulated["milestones"]) == 75,
          "Stable milestone count changed")
    old_scores = scores(ledger)
    assessment_scores = {
        route: Fraction(value["numerator"], value["denominator"])
        for route, value in assessment["route_scores_rational"].items()
    }
    check(old_scores == assessment_scores, "Independent old scores differ from assessment")
    proposed_old_evidence_scores = scores(simulated)
    check(proposed_old_evidence_scores == old_scores,
          "Refinement alone awards points")
    candidate = copy.deepcopy(simulated)
    child_map(b08_3(candidate))["B08.3.6"]["routes"]["wilson_majorana"]["status"] = "complete"
    candidate_scores = scores(candidate)
    check(candidate_scores["wilson_majorana"] == Fraction(1011, 25),
          "Candidate Wilson score differs")
    check(candidate_scores["wilson_majorana"] - old_scores["wilson_majorana"] == Fraction(1, 50),
          "Candidate increment differs from exactly two hundredths")
    check(Fraction("40.50") - candidate_scores["wilson_majorana"] == Fraction(3, 50),
          "Remaining distance to target differs")
    for route in ["native_original", "native_corners"]:
        check(candidate_scores[route] == old_scores[route], "Native score changes")
    check(sum(
        Fraction(child_map(b08_3(candidate))[identifier]["credit_units"], 100)
        for identifier in ["B08.3.3", "B08.3.4", "B08.3.5"]
    ) == Fraction(4, 25), "Unproved actual-sign/admissibility budget differs")
    full_parent_scores = {}
    for route in old_scores:
        original_complete = copy.deepcopy(ledger)
        proposed_complete = copy.deepcopy(simulated)
        for item in b08_3(original_complete)["credit_parts"]:
            item["routes"][route]["status"] = "complete"
        for item in b08_3(proposed_complete)["credit_parts"]:
            item["routes"][route]["status"] = "complete"
        old_full = scores(original_complete)[route]
        new_full = scores(proposed_complete)[route]
        check(old_full == new_full, "Complete original parent loses or gains credit: " + route)
        full_parent_scores[route] = str(new_full)
    for relative_path, expected in before.items():
        check(sha256((root / relative_path).read_bytes()) == expected,
              "Reviewed input changed while checking: " + relative_path)
    group("exact_rational_scores_and_parent_equivalence", {
        "old_scores": rational_strings(old_scores),
        "proposed_map_with_only_old_evidence": rational_strings(proposed_old_evidence_scores),
        "candidate_after_new_supplier_acceptance": rational_strings(candidate_scores),
        "accounting_only_increment": "0",
        "candidate_mathematical_increment": "1/50",
        "remaining_to_40_50": "3/50",
        "unproved_actual_sign_and_admissibility_budget": "4/25",
        "original_or_proposed_full_B08_3_scores": full_parent_scores,
        "old_atomic_gates": len(old_atoms),
        "new_atomic_gates": len(proposed_atoms),
        "stable_milestones": 75,
        "total_weight": "100",
        "scope": "Hypothetical statuses exist only in memory; no implementation or main-only credit is certified.",
    })

    receipt = {
        "reviewer": "ChatGPT, GPT-6 Astra Pro /root/full_differential_4050",
        "human": "Li Botao",
        "task": "cliff40-15 / Issue149",
        "input_commit": EXPECTED_COMMIT,
        "input_tree": EXPECTED_TREE,
        "bookkeeping_review_groups": len(groups),
        "new_primary_scientific_groups": 0,
        "canonical_writes": 0,
        "proposal_writes": 0,
        "all_passed": True,
        "groups": groups,
    }
    output.write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({
        "all_passed": True,
        "bookkeeping_review_groups": len(groups),
        "new_primary_scientific_groups": 0,
        "old_Wilson": str(old_scores["wilson_majorana"]),
        "candidate_Wilson": str(candidate_scores["wilson_majorana"]),
        "output": str(output),
    }))


if __name__ == "__main__":
    main()
