#!/usr/bin/env python3
"""Independent read-only preservation checks for the isolated map1.5 candidate.

This checker assigns no scientific credit. Final acceptance also requires the
actual publication bindings and distinct mathematical/criterion reviews.
"""
from __future__ import annotations

import argparse
import copy
from fractions import Fraction
import hashlib
import importlib.util
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
AREA = ROOT / "target4050-implementation"
BASELINE = AREA / "baseline"
CANDIDATE = AREA / "candidate"
OUT = Path(__file__).resolve().parent
PROPOSAL = ROOT / "susy-live/n1/research/cliff40_20261126/15/b08_complete_current_20261128/refinement/proposed_current_supplier_refinement.json"


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def read(path):
    return json.loads(path.read_text(), parse_float=Fraction)


def pin(path):
    data = path.read_bytes()
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}


def atomic(parent):
    if "credit_parts" not in parent:
        return [(parent, Fraction(parent["weight"]))]
    result = []
    for child in parent["credit_parts"]:
        if "credit_parts" in child:
            result.extend(atomic(child))
        else:
            result.append((child, Fraction(child["credit_units"], parent["credit_divisor"])))
    return result


def scores(ledger):
    return {route["id"]: sum((weight for milestone in ledger["milestones"]
                              for item, weight in atomic(milestone)
                              if item["routes"][route["id"]]["status"] == "complete"), Fraction(0))
            for route in ledger["routes"]}


def tuning(ledger):
    return next(child for milestone in ledger["milestones"] if milestone["id"] == "B08"
                for child in milestone["credit_parts"] if child["id"] == "B08.3")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=OUT / "implementation_preservation_checks.json")
    parser.add_argument("--require-proof", action="store_true")
    parser.add_argument("--candidate-manifest", type=Path)
    args = parser.parse_args()
    manifest_path = AREA / "baseline_manifest.json"
    manifest = read(manifest_path)
    input_binding = read(ROOT / "admissibility_delivery_tree_binding.json")
    require(manifest["input_commit"] == input_binding["commit"] ==
            "a539cdbd386742764ec36ba1e963eb8bededdca7", "wrong frozen input")
    require(manifest["input_tree"] == input_binding["tree"]["sha"] ==
            "b35ef6f10718326a06236506beaf14146032525e", "wrong frozen tree")
    require(input_binding["tree"]["truncated"] is False, "incomplete pinned tree")
    tree = {entry["path"]: entry["sha"] for entry in input_binding["tree"]["tree"]
            if entry["type"] == "blob"}
    candidate_manifest = None
    if args.candidate_manifest:
        candidate_manifest = read(args.candidate_manifest)
        require(candidate_manifest["input_commit"] == manifest["input_commit"] and
                candidate_manifest["input_tree"] == manifest["input_tree"],
                "frozen candidate manifest has different input")
        declared_paths = set()
        independently_changed = set()
        for item in candidate_manifest["files"]:
            require(item["path"] not in declared_paths, "duplicate candidate manifest path")
            declared_paths.add(item["path"])
            actual = pin(CANDIDATE / item["path"])
            require(actual == {"bytes": item["bytes"], "sha256": item["sha256"],
                               "git_blob": item["git_blob_sha"]},
                    ("candidate changed after freeze", item["path"]))
            if tree.get(item["path"]) != actual["git_blob"]:
                independently_changed.add(item["path"])
        require(independently_changed == {item["path"] for item in candidate_manifest["changed_files"]},
                "candidate changed-path manifest differs from complete input tree")
        require(all(item["path"] in declared_paths for item in manifest["files"]),
                "candidate manifest omits baseline file")
    archived = []
    changed = []
    for item in manifest["files"]:
        relative = item["path"]
        original = BASELINE / relative
        actual = pin(original)
        require(actual["sha256"] == item["sha256"] and
                actual["git_blob"] == item["git_blob_sha"] == tree[relative] and
                actual["bytes"] == item["bytes"], ("baseline not original", relative))
        if (CANDIDATE / relative).read_bytes() != original.read_bytes():
            changed.append(relative)
        if relative.startswith("n1/milestones/"):
            archive = CANDIDATE / "n1/milestones/history/map_1_4_0" / relative[len("n1/milestones/"):]
            require(archive.read_bytes() == original.read_bytes(),
                    ("incomplete or changed map1.4 archive", relative))
            archived.append(relative)

    old = read(BASELINE / "n1/milestones/ledger.json")
    new = read(CANDIDATE / "n1/milestones/ledger.json")
    proposal = read(PROPOSAL)
    require(old["map_version"] == "1.4.0" and new["map_version"] == "1.5.0", "wrong map transition")
    allowed_top = {"map_version", "assessment_date", "milestones", "evidence", "assessment_updates",
                   "scoring_revision", "scoring_revision_history"}
    require(set(new) == set(old), "unreviewed top-level ledger schema change")
    for key in set(old) - allowed_top:
        require(old[key] == new[key], ("changed historical ledger field", key))
    require(new["evidence"][:len(old["evidence"])] == old["evidence"], "old evidence prefix changed")
    require(new["assessment_updates"][:len(old["assessment_updates"])] == old["assessment_updates"],
            "old assessment history changed")
    require(new["scoring_revision_history"] == old["scoring_revision_history"] + [old["scoring_revision"]],
            "scoring revision history not retained exactly")
    require(len(old["evidence"]) == 815 and len(old["assessment_updates"]) == 39, "wrong historical baseline")
    require(len(new["milestones"]) == len(old["milestones"]) == 75, "stable milestone count changed")

    original_parent = tuning(old)
    current_parent = tuning(new)
    require([c["id"] for c in current_parent["credit_parts"]] ==
            ["B08.3.1", "B08.3.2", "B08.3.3", "B08.3.4", "B08.3.5", "B08.3.6"],
            "unreviewed child list")
    for key, value in proposal["retained_parent_fields"].items():
        require(original_parent[key] == current_parent[key] == value, ("changed original parent clause", key))
    require(current_parent["credit_conjunction"] == proposal["new_parent_credit_conjunction"],
            "unreviewed conjunction text")
    require(current_parent["credit_divisor"] == 100 and
            [c["credit_units"] for c in current_parent["credit_parts"]] == [1, 1, 4, 4, 8, 2],
            "unreviewed weights")
    require(sum(Fraction(c["credit_units"], 100) for c in current_parent["credit_parts"]) == Fraction(1, 5),
            "original parent budget changed")
    restored = copy.deepcopy(new["milestones"])
    restored_parent = tuning({"milestones": restored})
    restored_parent["credit_parts"].pop()
    restored_parent["credit_conjunction"] = original_parent["credit_conjunction"]
    for before, after in zip(original_parent["credit_parts"], restored_parent["credit_parts"]):
        if after["id"] in {"B08.3.3", "B08.3.4"}:
            after["credit_units"] = before["credit_units"]
        for route in ("native_original", "native_corners"):
            require(after["route_acceptance"][route][0] ==
                    proposal["administrative_native_share_text_change"]["new"],
                    ("unreviewed native administrative clause", after["id"], route))
            require(before["route_acceptance"][route][0] ==
                    proposal["administrative_native_share_text_change"]["old"], "wrong old native clause")
            after["route_acceptance"][route][0] = before["route_acceptance"][route][0]
    require(restored == old["milestones"], "some original milestone/acceptance/status was changed")

    supplier = current_parent["credit_parts"][-1]
    original_supplier = proposal["new_child"]
    for key in set(original_supplier) - {"routes"}:
        require(supplier[key] == original_supplier[key], ("changed reviewed new criterion", key))
    require(set(supplier) == set(original_supplier), "changed new criterion schema")
    for route in ("native_original", "native_corners"):
        require(supplier["routes"][route] == original_supplier["routes"][route], "new native intermediate credit")
    require(supplier["routes"]["wilson_majorana"]["excluded_claims"] ==
            original_supplier["routes"]["wilson_majorana"]["excluded_claims"], "new excluded claims removed")
    status = supplier["routes"]["wilson_majorana"]["status"]
    require(status in {"open", "complete"}, "unexpected supplier status")
    require(not args.require_proof or status == "complete", "new proof has not yet been bound")
    earned = Fraction(1, 50) if status == "complete" else Fraction(0)
    baseline_scores = {"native_original": Fraction(25), "native_corners": Fraction(26),
                       "wilson_majorana": Fraction(2021, 50)}
    require(scores(old) == baseline_scores, "wrong old score")
    expected_scores = {**baseline_scores, "wilson_majorana": Fraction(2021, 50) + earned}
    require(scores(new) == expected_scores, "independent exact atom sum differs")
    old_evidence_only = copy.deepcopy(new)
    tuning(old_evidence_only)["credit_parts"][-1]["routes"]["wilson_majorana"]["status"] = "open"
    require(scores(old_evidence_only) == baseline_scores, "subdivision alone awards credit")
    require(sum(category["weight"] for category in new["categories"]) == new["scoring"]["total"] == 100,
            "grand total changed")
    require(sum(len(atomic(m)) for m in new["milestones"]) == 86, "wrong new atomic count")
    require(all(item["routes"] == before["routes"]
                for item, before in zip(new["milestones"], old["milestones"])),
            "one of 225 original top-level route records changed")
    for item in current_parent["credit_parts"][2:5]:
        require(item["routes"]["wilson_majorana"]["status"] != "complete", "unproved actual tuning leaf completed")

    spec = importlib.util.spec_from_file_location("preservation_candidate_manager", CANDIDATE / "n1/milestones/manage.py")
    manager = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(manager)
    require(manager.validate(new) == [], "canonical manager rejected candidate")
    require(manager.assess(new)["route_scores"] == expected_scores, "manager and independent exact scores differ")
    require(manager.assess(new)["main_only_route_scores"] == manager.assess(old)["main_only_route_scores"] ==
            {"native_original": 20, "native_corners": 21, "wilson_majorana": 0},
            "unreviewed main-only credit change")
    for name, text in manager.products(new).items():
        require((CANDIDATE / "n1/milestones" / name).read_text() == text, ("stale generated milestone product", name))
    revision = new["scoring_revision"]
    for route in baseline_scores:
        for name in ("previous_route_scores_rational", "no_new_proof_route_scores_rational",
                     "revised_accounting_baseline_rational"):
            record = revision[name][route]
            require(Fraction(record["numerator"], record["denominator"]) == baseline_scores[route],
                    ("changed old-evidence score", name, route))
        record = revision["accounting_only_score_increment_rational"][route]
        require(Fraction(record["numerator"], record["denominator"]) == 0, "nonzero accounting-only increment")
        record = revision["new_mathematical_score_increment_rational"][route]
        require(Fraction(record["numerator"], record["denominator"]) ==
                (earned if route == "wilson_majorana" else 0), "wrong new mathematical increment")
    require(revision["previous_ledger_blob"] == pin(BASELINE / "n1/milestones/ledger.json")["git_blob"] and
            revision["previous_assessment_blob"] == pin(BASELINE / "n1/milestones/assessment.json")["git_blob"],
            "historical ledger or assessment blob changed")

    result = {
        "reviewer": "ChatGPT GPT-6 Astra Pro /root/physical_sign_4050",
        "human_operator": "Li Botao",
        "scope": "Read-only independent implementation and historical preservation; no new scientific claim",
        "input_commit": manifest["input_commit"], "input_tree": manifest["input_tree"],
        "baseline_manifest": pin(manifest_path), "proposal": pin(PROPOSAL),
        "candidate_manifest": pin(args.candidate_manifest) if args.candidate_manifest else None,
        "frozen_candidate_files_verified": len(candidate_manifest["files"]) if candidate_manifest else None,
        "frozen_changed_paths_verified": len(candidate_manifest["changed_files"]) if candidate_manifest else None,
        "candidate_ledger": pin(CANDIDATE / "n1/milestones/ledger.json"),
        "candidate_assessment": pin(CANDIDATE / "n1/milestones/assessment.json"),
        "candidate_manager": pin(CANDIDATE / "n1/milestones/manage.py"),
        "verified_original_baseline_files": len(manifest["files"]),
        "byte_identical_map1_4_archive_files": len(archived),
        "changed_original_candidate_paths": changed,
        "all_75_original_milestones_restored_exactly_after_only_approved_subdivision": True,
        "all_225_original_top_level_route_records_unchanged": True,
        "original_evidence_prefix": 815, "original_assessment_history_prefix": 39,
        "original_revision_history_retained_exactly": True,
        "old_evidence_scores": {k: str(v) for k, v in baseline_scores.items()},
        "candidate_scores": {k: str(v) for k, v in expected_scores.items()},
        "main_only_scores_preserved": {"native_original": "20", "native_corners": "21", "wilson_majorana": "0"},
        "accounting_increment": "0", "new_mathematical_increment": str(earned),
        "supplier_status": status, "review_status": revision["review_status"],
        "unchanged_full_physical_tuning_and_output_coupling_requirements": True,
        "actual_sign_admissibility_residual_leaves_completed": False,
        "grand_total": "100", "primary_scientific_groups_added_by_review": 0,
        "actual_publication_pins_and_review_acceptance_require_separate_final_check": True,
        "all_checked_preservation_and_arithmetic_conditions_passed": True,
        "review_script": pin(Path(__file__)),
    }
    args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({key: result[key] for key in (
        "verified_original_baseline_files", "byte_identical_map1_4_archive_files",
        "supplier_status", "review_status", "candidate_scores", "accounting_increment",
        "new_mathematical_increment", "all_checked_preservation_and_arithmetic_conditions_passed")}, indent=2))


if __name__ == "__main__":
    main()
