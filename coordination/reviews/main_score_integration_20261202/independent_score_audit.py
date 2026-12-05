#!/usr/bin/env python3
"""Replay the frozen main-integration review; no writes or score updates.

Run on the reviewed revision:
  python3 -I -B coordination/reviews/main_score_integration_20261202/independent_score_audit.py

This archival audit intentionally binds its accepted source. Future scientific
updates need their own review and are not supposed to satisfy these frozen hashes.
"""
import argparse
from fractions import Fraction
import hashlib
import json
from pathlib import Path

def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()

def canonical(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(",", ":"),
                                     ensure_ascii=False).encode()).hexdigest()

def rational(value):
    number = Fraction(value)
    return {"numerator": number.numerator, "denominator": number.denominator}

def leaves(nodes):
    result = []
    def visit(node, weight):
        children = node.get("credit_parts", [])
        if children:
            divisor = node["credit_divisor"]
            assert sum((Fraction(c["credit_units"], divisor) for c in children), Fraction()) == weight
            for child in children:
                visit(child, Fraction(child["credit_units"], divisor))
        else:
            result.append((node, weight))
    for node in nodes:
        visit(node, Fraction(node["weight"]))
    return result

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[3])
    parser.add_argument("--bindings", type=Path,
                        default=Path(__file__).with_name("immutable_accounting_bindings.json"))
    args = parser.parse_args()
    root = args.root
    bound = json.loads(args.bindings.read_text())
    for entry in bound["milestone_files"]:
        content = (root / entry["path"]).read_bytes()
        assert blob(content) == entry["sha"], entry["path"]
        assert len(content) == entry["size"], entry["path"]
    raw = (root / "n1/milestones/ledger.json").read_text()
    ledger = json.loads(raw)
    exact = json.loads(raw, parse_float=Fraction)
    assert ledger["map_version"] == "1.5.0"
    fields = bound["original_criterion_fields"]
    assert canonical([{key: node.get(key) for key in fields}
                      for node in ledger["milestones"]]) == bound["original_criteria_sha256"]
    assert canonical(ledger["evidence"][:bound["main_evidence_prefix_count"]]) == bound["main_evidence_prefix_sha256"]
    assert canonical(ledger["categories"]) == bound["category_sha256"]
    assert canonical(ledger["completion_target"]) == bound["completion_target_sha256"]
    atoms = leaves(exact["milestones"])
    assert len(atoms) == 86
    assert sum((weight for _, weight in atoms), Fraction()) == 100
    totals = {route["id"]: sum((weight for node, weight in atoms
                               if node["routes"][route["id"]]["status"] == "complete"), Fraction())
              for route in exact["routes"]}
    assert totals == {"native_original": Fraction(25), "native_corners": Fraction(26),
                      "wilson_majorana": Fraction(1012, 25)}
    complete = {node["id"]: rational(weight) for node, weight in atoms
                if node["id"].startswith("B08.") and node["routes"]["wilson_majorana"]["status"] == "complete"}
    incomplete = {node["id"]: node["routes"]["wilson_majorana"]["status"]
                  for node, _ in atoms if node["id"] in ("B08.3.3", "B08.3.5", "B08.4", "B08.5")}
    assert incomplete == {"B08.3.3": "open", "B08.3.5": "open", "B08.4": "open", "B08.5": "partial"}
    assessment = (root / "n1/milestones/assessment.json").read_bytes()
    assert blob(assessment) == bound["assessment_blob"]
    assert assessment == (root / "coordination/assessment.json").read_bytes()
    project = json.loads((root / "coordination/project.json").read_text())
    assert canonical(project["routes"]) == bound["main_project_routes_sha256"]
    assert canonical(project["research_priority"]) == bound["main_priority_sha256"]
    assert canonical(project["pull_requests"][:bound["main_pr_prefix_count"]]) == bound["main_pr_prefix_sha256"]
    assert project["milestone_source"]["commit"] == bound["assessment_commit"]
    assert project["milestone_source"]["assessment_blob"] == bound["assessment_blob"]
    assert blob((root / "coordination/tasks.json").read_bytes()) == bound["main_tasks_blob"]
    rendered = (root / "COORDINATION.md").read_text()
    assert "40.48/100" in rendered and "November OpenAI" in rendered
    assert "[ARCHIVED]" in rendered and "[ACTIVE CORE]" in rendered
    result = {
        "status": "passed",
        "reviewer": "/root/score_audit",
        "human_operator": "Li Botao",
        "system": "ChatGPT, GPT-6 Astra Pro",
        "main_input": bound["main_input"],
        "main_root_tree": bound["main_root_tree"],
        "accepted_scoring_source": bound["accepted_score_input"],
        "milestone_tree": bound["milestone_tree"],
        "exact_milestone_blob_matches": len(bound["milestone_files"]),
        "preserved_original_milestone_criteria": len(ledger["milestones"]),
        "preserved_main_evidence_records": bound["main_evidence_prefix_count"],
        "preserved_main_pr_records": bound["main_pr_prefix_count"],
        "atomic_gates": len(atoms),
        "total_points": 100,
        "route_scores_rational": {key: rational(value) for key, value in totals.items()},
        "complete_B08_leaf_weights": complete,
        "retained_incomplete_atoms": incomplete,
        "main_priority_preserved": True,
        "main_route_archival_scopes_preserved": True,
        "main_task_registry_preserved": True,
        "assessment_blob": bound["assessment_blob"],
        "new_mathematical_increment_from_this_integration": rational(0),
        "new_scientific_awards_from_this_integration": [],
        "historical_main_to_imported_score_difference": rational(Fraction(12, 25)),
        "historical_accounting_reclassifications": rational(Fraction(11, 50)),
        "historical_previously_reviewed_new_proofs": rational(Fraction(13, 50)),
    }
    print(json.dumps(result, indent=2, sort_keys=True))

if __name__ == "__main__":
    main()
