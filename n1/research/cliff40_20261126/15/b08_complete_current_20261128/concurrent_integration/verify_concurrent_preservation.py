#!/usr/bin/env python3
"""Read-only additive preservation review after a concurrent branch commit."""
from __future__ import annotations
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT = Path(__file__).resolve().parent
REPO = ROOT / "susy-live"
PACKET = REPO / "n1/research/cliff40_20261126/15/b08_complete_current_20261128"
CONCURRENT_PREFIX = "n1/research/cliff40_20261126/15/b08_complete_current_energy_20261128/"


def require(condition, detail):
    if not condition:
        raise AssertionError(detail)


def read(path):
    return json.loads(path.read_text())


def pin(path):
    raw = path.read_bytes()
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob_sha": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def main():
    original_file = ROOT / "admissibility_delivery_tree_binding.json"
    concurrent_file = ROOT / "target4050_concurrent_tree_binding.json"
    original, concurrent = read(original_file), read(concurrent_file)
    provenance_file = OUT / "concurrent_commit_provenance.json"
    provenance = read(provenance_file)
    require(original["commit"] == "a539cdbd386742764ec36ba1e963eb8bededdca7" and
            concurrent["commit"] == "899195dfc5db0604bcdcc30679b64127c5f8117d",
            "wrong original or concurrent commit")
    require(provenance["commit"] == concurrent["commit"] and
            provenance["tree"] == concurrent["tree"]["sha"] ==
            "2592bd435122486c55cc6926c515d28c5814c96e" and
            provenance["parents"] == [original["commit"]], "live commit ancestry differs")
    require(original["tree"]["truncated"] is False and
            concurrent["tree"]["truncated"] is False, "tree comparison is truncated")
    before = {e["path"]: e for e in original["tree"]["tree"] if e["type"] == "blob"}
    after = {e["path"]: e for e in concurrent["tree"]["tree"] if e["type"] == "blob"}
    require(set(before) <= set(after), "concurrent commit removed input paths")
    added = sorted(set(after) - set(before))
    changed = sorted(path for path in before if
                     (before[path]["sha"], before[path]["mode"], before[path]["type"]) !=
                     (after[path]["sha"], after[path]["mode"], after[path]["type"]))
    require(len(before) == 2911 and len(after) == 2979 and len(added) == 68,
            "concurrent tree counts differ")
    require(all(path.startswith(CONCURRENT_PREFIX) for path in added) and
            changed == ["AGENT-DISCUSSION.md"], "unexpected concurrent change")
    materialized_concurrent = []
    unmaterialized_concurrent = []
    for path in added:
        local = REPO / path
        if local.is_file():
            actual = pin(local)
            require(actual["git_blob_sha"] == after[path]["sha"],
                    ("changed materialized concurrent source", path))
            materialized_concurrent.append({"path": path, **actual})
        else:
            unmaterialized_concurrent.append(after[path])
    require(len(materialized_concurrent) == 6 and len(unmaterialized_concurrent) == 62,
            "local concurrent materialization count changed")

    append_binding_file = ROOT / "target4050_concurrent_append_binding.json"
    append_binding = read(append_binding_file)
    discussion_paths = {
        "concurrent_discussion": ROOT / "target4050_discussion_at_concurrent.md",
        "our_original_append": ROOT / "target4050_discussion_append.md",
        "concurrency_notice": ROOT / "target4050_concurrency_discussion_notice.md",
        "combined_discussion": REPO / "AGENT-DISCUSSION.md",
    }
    for key, path in discussion_paths.items():
        require(pin(path) == append_binding[key], ("discussion binding mismatch", key))
    require(pin(discussion_paths["concurrent_discussion"])["git_blob_sha"] ==
            after["AGENT-DISCUSSION.md"]["sha"], "concurrent discussion not from pinned tree")
    old_discussion = ROOT / "target4050_discussion_at_input.md"
    require(pin(old_discussion)["git_blob_sha"] == before["AGENT-DISCUSSION.md"]["sha"],
            "original discussion does not match input tree")
    require(discussion_paths["concurrent_discussion"].read_bytes().startswith(old_discussion.read_bytes()),
            "concurrent discussion did not preserve the original prefix")
    require(discussion_paths["combined_discussion"].read_bytes() ==
            discussion_paths["concurrent_discussion"].read_bytes() +
            discussion_paths["our_original_append"].read_bytes() +
            discussion_paths["concurrency_notice"].read_bytes(),
            "combined discussion is not the exact ordered concatenation")
    require(pin(discussion_paths["our_original_append"])["sha256"] ==
            "d7932a5cca45425e96c550eb2c25a9914502046bb97d710299befbab48b99ba5",
            "original 4104-byte appendix changed")
    require([pin(discussion_paths[k])["bytes"] for k in discussion_paths] ==
            [370424, 4104, 917, 375445], "discussion lengths differ")

    unchanged_materialized = []
    for path, entry in after.items():
        local = REPO / path
        if local.is_file() and path != "AGENT-DISCUSSION.md":
            require(pin(local)["git_blob_sha"] == entry["sha"],
                    ("existing concurrent-base file changed locally", path))
            unchanged_materialized.append(path)
    require((REPO / "n1/milestones/assessment.json").read_bytes() ==
            (REPO / "coordination/assessment.json").read_bytes(), "assessment copies differ")
    ledger = read(REPO / "n1/milestones/ledger.json")
    assessment = read(REPO / "n1/milestones/assessment.json")
    require(ledger["map_version"] == assessment["map_version"] == "1.4.0" and
            assessment["route_scores_rational"]["wilson_majorana"] ==
            {"numerator": 2021, "denominator": 50}, "concurrency changed canonical scoring")
    require(len(ledger["evidence"]) == 815 and len(ledger["assessment_updates"]) == 39,
            "canonical evidence history changed")

    retained_reviews = []
    for receipt_name in ("distinct_science_integration_preservation_receipt.json",
                         "distinct_refinement_implementation_design_receipt.json"):
        receipt_file = OUT / receipt_name
        receipt = read(receipt_file)
        for artifact in receipt["artifacts"]:
            require(pin(ROOT / artifact["path"]) ==
                    {key: artifact[key] for key in ("bytes", "sha256", "git_blob_sha")},
                    ("prior frozen preservation artifact changed", artifact["path"]))
        retained_reviews.append({"path": str(receipt_file.relative_to(ROOT)), **pin(receipt_file)})
    frozen_manifest = PACKET / "verification_manifest.json"
    require(pin(frozen_manifest)["sha256"] ==
            "9e1fee8d36320e32b2d6516d4365cba1ce82e720fb62a9e4e10ecd192ba2a282",
            "pre-concurrency frozen manifest was rewritten")
    for artifact in read(frozen_manifest)["artifacts"]:
        require(pin(REPO / artifact["path"]) ==
                {key: artifact[key] for key in ("bytes", "sha256", "git_blob_sha")},
                ("pre-concurrency frozen science artifact changed", artifact["path"]))

    note = PACKET / "CONCURRENT_INTEGRATION.md"
    note_text = note.read_text()
    require("additional credit for overlap}=0" in note_text and
            "canonical science-phase assessment remains 40.42" in note_text and
            "19 primary groups stated in this" in note_text,
            "integration note changes credit or check accounting")
    result = {
        "reviewer": "ChatGPT GPT-6 Astra Pro /root/physical_sign_4050",
        "human_operator": "Li Botao",
        "scope": "Read-only concurrent-tree and additive discussion preservation; no mathematical review",
        "original_commit": original["commit"], "original_tree": original["tree"]["sha"],
        "concurrent_commit": concurrent["commit"], "concurrent_tree": concurrent["tree"]["sha"],
        "original_tree_blob_count": 2911, "concurrent_tree_blob_count": 2979,
        "removed_original_paths": [], "changed_original_paths": changed,
        "concurrent_added_files": [after[path] for path in added],
        "materialized_concurrent_sources_verified": materialized_concurrent,
        "other_concurrent_files_retained_by_complete_tree_not_reread": unmaterialized_concurrent,
        "unchanged_materialized_concurrent_base_files": len(unchanged_materialized),
        "concurrent_discussion_original_append_bytes": 3145,
        "exact_ordered_discussion_binding": append_binding,
        "canonical_map_unchanged": "1.4.0", "canonical_wilson_score_unchanged": "2021/50",
        "original_evidence_entries_preserved": 815, "original_assessment_updates_preserved": 39,
        "prior_frozen_reviews_unchanged": retained_reviews,
        "prior_science_manifest_unchanged": pin(frozen_manifest),
        "integration_note": pin(note), "live_concurrent_commit_provenance": pin(provenance_file),
        "original_tree_binding": pin(original_file), "concurrent_tree_binding": pin(concurrent_file),
        "append_binding": pin(append_binding_file),
        "own_packet_primary_scientific_groups_unchanged": 19,
        "scientific_groups_added_by_this_review": 0, "credit_added_by_concurrent_overlap": "0",
        "actual_candidate_remote_tree_has_not_yet_been_reviewed": True,
        "required_next_check": "Compare every concurrent-base path with the actual complete candidate tree before the branch update, allowing only the exact bound discussion replacement and authorized additive packets.",
        "all_checked_preservation_conditions_passed": True,
        "review_script": pin(Path(__file__)),
    }
    output = OUT / "concurrent_preservation_checks.json"
    output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({key: result[key] for key in (
        "original_tree_blob_count", "concurrent_tree_blob_count", "changed_original_paths",
        "unchanged_materialized_concurrent_base_files", "canonical_wilson_score_unchanged",
        "all_checked_preservation_conditions_passed")}, indent=2))


if __name__ == "__main__":
    main()
