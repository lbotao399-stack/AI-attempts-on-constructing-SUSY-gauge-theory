"""Reproduce a reviewed overlap gate from its exact ledger and published Git objects."""

import argparse
from copy import deepcopy
from fractions import Fraction
import hashlib
import importlib.util
import json
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("milestone_manager", HERE / "manage.py")
manager = importlib.util.module_from_spec(spec)
spec.loader.exec_module(manager)
ROUTE = "adjoint_overlap"
PACKETS = {
    "A09": ("reviews/overlap_a09_20261205/a09_exact.json",
            "a41fbf695c9aa379e745d22016f2b6c56e61ccf25f0fcb8ed1952446bfc46036"),
}


def git(*args):
    return subprocess.check_output(["git", *args], cwd=HERE)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def packet(gate):
    path, digest = PACKETS[gate]
    raw = (HERE / path).read_bytes()
    require(hashlib.sha256(raw).hexdigest() == digest, "Gate packet hash mismatch.")
    return json.loads(raw)


def build(gate):
    record = packet(gate)
    base = record["base"]
    require(git("rev-parse", base + "^{tree}").decode().strip() == record["base_tree"],
            "Baseline tree mismatch.")
    ledger_ref = base + ":n1/milestones/ledger.json"
    require(git("rev-parse", ledger_ref).decode().strip() == record["base_ledger"],
            "Baseline ledger mismatch.")
    original = json.loads(git("show", ledger_ref), parse_float=Fraction)
    previous = manager.assess(original)
    require(previous["route_scores"][ROUTE] == record["previous"], "Unexpected baseline score.")
    ledger = deepcopy(original)
    sources = {entry["id"] for entry in ledger["evidence"]}
    refs = list(record["existing"])
    require(all(ref["source"] in sources for ref in refs), "Missing inherited evidence.")
    reviews = []
    for entry in record["sources"]:
        commit, path = entry["commit"], entry["path"]
        key = commit + ":" + path
        require(key not in sources and git("rev-parse", key).decode().strip() == entry["git_blob"],
                "Incorrect or repeated source " + key)
        require(hashlib.sha256(git("show", key)).hexdigest() == entry["sha256"],
                "Source content mismatch " + key)
        sources.add(key)
        ledger["evidence"].append(dict(id=key, path=path, commit=commit, blob_sha=entry["git_blob"],
            availability="open_pull_request", pull_request=record["proof_pr"], kind=entry["kind"],
            url="https://github.com/" + ledger["repository"] + "/blob/" + commit + "/" + path))
        refs.append(dict(source=key, sections=entry["sections"], scope=entry["scope"]))
        if entry["kind"] == "scope_review":
            reviews.append(commit)
    require(len(reviews) == 1, "One distinct analytic review must be pinned.")
    row = next(row for row in ledger["milestones"] if row["id"] == gate)
    require(row["routes"][ROUTE]["status"] != "complete", "Gate already credited.")
    row["routes"][ROUTE] = dict(status="complete", closure_note=record["conclusion"],
        closure_evidence=refs, hypothesis_checks=record["hypotheses"],
        excluded_claims=record["exclusions"], next_action=record["next_action"])
    row["evidence"].extend(ref for ref in refs if ref not in row["evidence"])
    delta = row["weight"]
    ledger["assessment_updates"].append(dict(commit=reviews[0], previous_assessment=base,
        change_type="reviewed_overlap_" + gate + "_proof", summary=record["conclusion"],
        route_point_deltas_rational={r: manager.rational_record(delta if r == ROUTE else 0)
                                     for r in previous["route_scores"]},
        accounting_only_point_deltas_rational={r: manager.rational_record(0)
                                               for r in previous["route_scores"]},
        completed_route_atoms=[ROUTE + ":" + gate]))
    ledger["assessed_main"], ledger["assessed_main_tree"] = base, record["base_tree"]
    ledger["route_assessment_scopes"][ROUTE].update(assessed_main=base, latest_scope_review_commit=reviews[0])
    ledger["review_scope"] += " " + gate + " on adjoint overlap received separate scope review in PR #" + str(record["proof_pr"]) + "."
    errors = manager.validate(ledger)
    require(not errors, repr(errors))
    result = manager.assess(ledger)
    require(record["result"] == record["previous"] + delta, "Packet delta mismatch.")
    require(result["route_scores"] == previous["route_scores"] | {ROUTE: record["result"]},
            "Unexpected reviewed score.")
    require(result["main_only_route_scores"] == previous["main_only_route_scores"],
            "Unexpected main-only credit.")
    return ledger


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("gate", choices=PACKETS)
    parser.add_argument("output_dir", type=Path)
    args = parser.parse_args()
    if args.output_dir.exists() and any(args.output_dir.iterdir()):
        parser.error("Choose an empty output directory for the reproduced ledger.")
    result = build(args.gate)
    args.output_dir.mkdir(parents=True, exist_ok=True)
    for name, data in {"ledger.json": manager.exact_json(result) + "\n", **manager.products(result)}.items():
        (args.output_dir / name).write_text(data, encoding="utf-8")
    print(manager.exact_json(manager.assess(result)["route_scores"]))
