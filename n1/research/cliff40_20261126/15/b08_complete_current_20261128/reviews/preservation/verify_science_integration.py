#!/usr/bin/env python3
"""Read-only integration/preservation checks, excluding mathematical self-review."""

from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import re


ROOT = Path(__file__).resolve().parents[1]
REPO = ROOT / "susy-live"
PACKET = REPO / "n1/research/cliff40_20261126/15/b08_complete_current_20261128"
OUT = Path(__file__).resolve().parent
INPUT = "a539cdbd386742764ec36ba1e963eb8bededdca7"


def pin(path):
    data = path.read_bytes()
    return {
        "bytes": len(data),
        "sha256": hashlib.sha256(data).hexdigest(),
        "git_blob": hashlib.sha1(
            b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest(),
    }


def require(condition, detail):
    if not condition:
        raise AssertionError(detail)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path,
                        default=OUT / "science_integration_checks.json")
    args = parser.parse_args()
    integration_file = ROOT / "target4050_integration_receipt.json"
    integration = json.loads(integration_file.read_text())
    require(integration.get("exact_byte_copies") is True,
            "integration receipt does not declare exact copies")
    binding_file = ROOT / "admissibility_delivery_tree_binding.json"
    binding = json.loads(binding_file.read_text())
    require(binding["commit"] == INPUT, "wrong input commit")
    require(binding["tree"]["truncated"] is False, "input tree incomplete")
    input_blobs = {entry["path"]: entry["sha"]
                   for entry in binding["tree"]["tree"]
                   if entry["type"] == "blob"}

    copies = []
    destinations = set()
    for item in integration["copied_files"]:
        source = ROOT / item["source"]
        destination = PACKET / item["destination"]
        require(destination.resolve().is_relative_to(PACKET.resolve()),
                "copy destination escapes new science packet")
        require(item["destination"] not in destinations, "duplicate destination")
        destinations.add(item["destination"])
        source_pin, destination_pin = pin(source), pin(destination)
        require(source_pin == destination_pin, ("copy changed", item))
        require(source_pin["sha256"] == item["sha256"], ("stale receipt", item))
        copies.append({**item, "git_blob": source_pin["git_blob"]})

    discussion_original = ROOT / "target4050_discussion_at_input.md"
    discussion_append = ROOT / "target4050_discussion_append.md"
    discussion = REPO / "AGENT-DISCUSSION.md"
    require(pin(discussion_original)["git_blob"] == input_blobs["AGENT-DISCUSSION.md"] ==
            "a1282d29a01f1b2eb4b046a882307f666ed00694",
            "discussion original does not match the pinned input")
    require(pin(discussion_append)["bytes"] == 4104 and
            pin(discussion_append)["sha256"] ==
            "d7932a5cca45425e96c550eb2c25a9914502046bb97d710299befbab48b99ba5",
            "authorized discussion appendix differs")
    require(discussion.read_bytes() == discussion_original.read_bytes() +
            discussion_append.read_bytes(),
            "discussion is not the exact preserved prefix plus authorized appendix")
    allowed_append = {
        "path": "AGENT-DISCUSSION.md",
        "original": pin(discussion_original),
        "exact_append": pin(discussion_append),
        "result": pin(discussion),
        "original_bytes_preserved_as_prefix": True,
    }

    matched_input = []
    unlisted_outside_packet = []
    for path in sorted(REPO.rglob("*")):
        if not path.is_file():
            continue
        relative = path.relative_to(REPO).as_posix()
        if relative in input_blobs:
            actual = pin(path)
            if relative == "AGENT-DISCUSSION.md":
                continue
            require(actual["git_blob"] == input_blobs[relative],
                    ("changed preexisting input file", relative, actual))
            matched_input.append(relative)
        elif not path.is_relative_to(PACKET) and "__pycache__" not in path.parts:
            unlisted_outside_packet.append(relative)

    assessment = REPO / "n1/milestones/assessment.json"
    coordination_assessment = REPO / "coordination/assessment.json"
    require(assessment.read_bytes() == coordination_assessment.read_bytes(),
            "canonical assessment snapshots differ")
    ledger = json.loads((REPO / "n1/milestones/ledger.json").read_text())
    old_assessment = json.loads(assessment.read_text())
    require(ledger["map_version"] == "1.4.0", "science phase changed map")
    require(old_assessment["map_version"] == "1.4.0", "science phase changed assessment")
    rational = old_assessment["route_scores_rational"]["wilson_majorana"]
    require(Fraction(rational["numerator"], rational["denominator"]) ==
            Fraction(2021, 50), "science-only score differs from 40.42")

    primary = {}
    receipt_fields = [
        ("logarithmic", "logarithmic/checks.json", "primary_grouped_checks"),
        ("fractional", "fractional/fractional_inverse_checks.json", "primary_grouped_checks"),
        ("anchor", "anchor/complete_electric_anchor_checks.json", "primary_scientific_check_groups"),
        ("smoothing", "smoothing/smoothing_upper_checks.json", "primary_grouped_checks"),
        ("normalization", "normalization/actual_current_normalization_checks.json", "primary_exact_groups"),
    ]
    check_pins = {}
    for component, relative, field in receipt_fields:
        data = json.loads((PACKET / relative).read_text())
        primary[component] = data[field]
        require(data.get("all_passed", data.get("all_groups_passed")) is True,
                ("failed primary receipt", relative))
        require(len(data["groups"]) == data[field], ("group-count mismatch", relative))
        check_pins[relative] = pin(PACKET / relative)
    reference = json.loads(
        (PACKET / "reference/complete_n36_reference_certificate_256.json").read_text())
    constants = json.loads(
        (PACKET / "reference/reference_threshold_constants_certificate.json").read_text())
    require(reference["all_boxes_pass"] is True and reference["mass_boxes"] == 256,
            "reference cap not certified")
    require(reference["spatial_modes"] == 36**3, "reference mode count changed")
    require(constants["all_passed"] is True and constants["primary_group_count"] == 1,
            "reference threshold group missing")
    primary["reference"] = 2
    require(primary == {"logarithmic": 3, "fractional": 4, "anchor": 3,
                        "smoothing": 4, "normalization": 3, "reference": 2},
            "unexpected primary group accounting")
    require(sum(primary.values()) == 19, "nineteen-group accounting failed")

    readme = (PACKET / "README.md").read_text()
    require("3+4+3+4+3+2=19" in readme, "README count differs")
    require(("full interacting " + chr(96) + "N=36" + chr(96) +
             " gauge/Majorana integral was not executed") in readme,
            "full-integral limitation omitted")
    require("P_0(" not in readme, "undefined normalized-reference P_0 remains")
    require("Reviewer replays" in readme and "do not add primary groups" in readme,
            "replay counting boundary omitted")
    require("40.44" in readme and "40.50" in readme and
            "does not itself change the canonical" in readme,
            "science-phase scoring scope missing")
    require(pin(PACKET / "anchor/complete_electric_commutator_anchor.md")["sha256"] ==
            "be3e8cf6eb276bfb83ce9e00784e1b99f8d5030a6ecb610ab84842a36445f1a4",
            "corrected accepted anchor changed")
    require(pin(PACKET / "reviews/normalization/distinct_actual_current_normalization_review.md")["sha256"] ==
            "26b50c1935fe663219c6b9284acb8bbc2bfe4b0fe7e3914dbbfdd23f850c2e13",
            "distinct mathematical acceptance changed")
    rejected = PACKET / "anchor/history/rejected_mixed_frame_draft/complete_electric_commutator_anchor.md"
    require(pin(rejected)["sha256"] ==
            "f5a32e5c389be93e1c5bb371c48a1e42ec81fcc2ea5a121ce899ff267a3f135b",
            "rejected history was not retained")

    proposal = json.loads(
        (PACKET / "refinement/proposed_current_supplier_refinement.json").read_text())
    b08 = next(item for item in ledger["milestones"] if item["id"] == "B08")
    tuning = next(item for item in b08["credit_parts"] if item["id"] == "B08.3")
    require(all(tuning[key] == value
                for key, value in proposal["retained_parent_fields"].items()),
            "proposal rewrites retained original parent fields")
    require(proposal["accounting"]["candidate_new_mathematical_increment"] == "1/50",
            "proposal claims more than two hundredths")
    require(proposal["accounting"]["accounting_only_increment"] == "0",
            "proposal claims retrospective accounting credit")
    require(Fraction(2021, 50) + Fraction(1, 50) == Fraction(1011, 25),
            "exact proposed total")
    require(Fraction(81, 2) - Fraction(1011, 25) == Fraction(3, 50),
            "exact remaining target difference")

    manifest_file = PACKET / "verification_manifest.json"
    manifest = json.loads(manifest_file.read_text())
    require(manifest["scientific_input_commit"] == INPUT and
            manifest["complete_input_tree"] == binding["tree"]["sha"] and
            manifest["complete_input_blob_count"] == len(input_blobs),
            "science manifest changed the pinned input")
    require(manifest["exact_copy_count"] == len(copies),
            "final science copy count differs")
    require(manifest["artifact_count_excluding_manifest_and_later_preservation_review"] ==
            len(manifest["artifacts"]), "final artifact count differs")
    require(manifest["total_primary_scientific_check_groups"] == 19 and
            sum(item["groups"] for item in manifest["primary_scientific_check_groups"]) == 19,
            "manifest primary count differs")
    require(manifest["full_interacting_N36_integral_executed"] is False and
            manifest["root_group_input_detail"] ==
            {"rational_SU2_evaluations": 512, "distinct_input_pairs": 32},
            "manifest overstates verification scope")
    artifact_paths = set()
    for item in manifest["artifacts"]:
        path = REPO / item["path"]
        require(path.resolve().is_relative_to(PACKET.resolve()) and
                path != manifest_file and item["path"] not in artifact_paths,
                "manifest circular, duplicate or escaping artifact")
        artifact_paths.add(item["path"])
        actual = pin(path)
        require(actual == {"bytes": item["bytes"], "sha256": item["sha256"],
                           "git_blob": item["git_blob_sha"]},
                ("manifest artifact differs", item["path"]))
    require(all((PACKET / relative).relative_to(REPO).as_posix() in artifact_paths
                for relative in destinations), "copied artifact absent from manifest")
    for item in manifest["canonical_scoring_inputs_unchanged"]:
        actual = pin(REPO / item["path"])
        require(actual["git_blob"] == item["git_blob_sha"] == input_blobs[item["path"]] and
                actual["sha256"] == item["sha256"] and actual["bytes"] == item["bytes"],
                ("manifest canonical scoring input differs", item["path"]))

    criterion_receipt_file = PACKET / "reviews/criterion/distinct_current_supplier_criterion_review_receipt.json"
    criterion_receipt = json.loads(criterion_receipt_file.read_text())
    require(criterion_receipt["approved_new_supplier_credit"] == "1/50" and
            criterion_receipt["accounting_only_increment"] == "0" and
            criterion_receipt["candidate_new_score_after_adoption"] == "1011/25",
            "criterion acceptance and proposed arithmetic differ")
    require(criterion_receipt["reviewer"] != criterion_receipt["criterion_and_budget_author"] and
            criterion_receipt["independence_disclosure"]["authored_new_criterion_or_budget"] is False,
            "criterion author self-approved")
    require(criterion_receipt["verification"]["primary_scientific_groups_added"] == 0 and
            criterion_receipt["verification"]["failures"] == [],
            "criterion bookkeeping scope differs")
    require(criterion_receipt["reviewed_proposal"]["sha256"] ==
            pin(PACKET / "refinement/proposed_current_supplier_refinement.json")["sha256"],
            "criterion review names different proposal")
    for item in criterion_receipt["artifacts"]:
        copied = PACKET / "reviews/criterion" / Path(item["path"]).name
        actual = pin(copied)
        require(actual["sha256"] == item["sha256"] and
                actual["git_blob"] == item["git_blob_sha"] and actual["bytes"] == item["bytes"],
                "criterion review artifact receipt is stale")
    criterion_text = (PACKET / "reviews/criterion/distinct_current_supplier_criterion_review.md").read_text()
    require(re.search(re.escape("\\frac{K_0^2}{4(\\log N)^2}") +
                      r"\s*\+\s*" + re.escape("3\\cdot2^{43}K_0"), criterion_text),
            "kinetic family display omits its sum sign")

    extra = sorted(path.relative_to(PACKET).as_posix()
                   for path in PACKET.rglob("*")
                   if path.is_file() and path.relative_to(PACKET).as_posix()
                   not in destinations)
    result = {
        "reviewer": "ChatGPT GPT-6 Astra Pro /root/physical_sign_4050",
        "human_operator": "Li Botao",
        "scope": "Read-only science integration and historical preservation; no mathematical self-review",
        "input_commit": INPUT,
        "input_tree": binding["tree"]["sha"],
        "integration_receipt": pin(integration_file),
        "frozen_science_manifest": pin(manifest_file),
        "manifest_artifacts_verified": len(manifest["artifacts"]),
        "manifest_canonical_scoring_inputs_verified": len(manifest["canonical_scoring_inputs_unchanged"]),
        "distinct_criterion_receipt": pin(criterion_receipt_file),
        "exact_copied_file_count": len(copies),
        "exact_copies": copies,
        "preexisting_materialized_input_files_verified": len(matched_input),
        "preexisting_input_file_changes": [allowed_append],
        "other_preexisting_input_file_changes": [],
        "total_input_tree_blobs": len(input_blobs),
        "absent_input_tree_blobs_not_locally_verified": len(input_blobs) - len(matched_input) - 1,
        "materialized_input_paths": matched_input,
        "unlisted_local_files_outside_new_packet": unlisted_outside_packet,
        "additional_new_packet_files": extra,
        "additional_file_pins": {relative: pin(PACKET / relative) for relative in extra},
        "old_evidence_objects_preserved": len(ledger["evidence"]),
        "old_assessment_updates_preserved": len(ledger["assessment_updates"]),
        "canonical_map_unchanged": "1.4.0",
        "canonical_wilson_score_unchanged": "2021/50",
        "assessment_copies_identical": True,
        "primary_scientific_groups": primary,
        "primary_group_total": 19,
        "reviewer_replays_and_history_add_groups": False,
        "full_interacting_N36_integral_claimed": False,
        "corrected_anchor_mathematics_accepted_by_distinct_other_review": True,
        "own_anchor_mathematics_self_reviewed": False,
        "check_receipt_pins": check_pins,
        "all_integration_and_preservation_checks_passed": True,
        "new_scientific_groups_from_this_review": 0,
        "review_script": pin(Path(__file__)),
    }
    args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({key: result[key] for key in [
        "exact_copied_file_count", "preexisting_materialized_input_files_verified",
        "old_evidence_objects_preserved", "old_assessment_updates_preserved",
        "canonical_map_unchanged", "canonical_wilson_score_unchanged",
        "primary_group_total", "additional_new_packet_files",
        "all_integration_and_preservation_checks_passed"]}, indent=2))


if __name__ == "__main__":
    main()
