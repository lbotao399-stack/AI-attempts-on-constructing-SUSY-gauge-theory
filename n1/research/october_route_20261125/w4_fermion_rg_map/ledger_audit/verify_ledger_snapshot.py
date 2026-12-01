#!/usr/bin/env python3
"""Verify retrieved Git blobs and recompute ledger accounting, not proofs."""

import argparse
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    registry = json.loads((root / "source_registry.json").read_text())
    checks = []
    for source in registry["sources"]:
        raw = (root / source["local_path"]).read_bytes()
        git_sha = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
        if git_sha != source["git_blob_sha"]:
            raise ValueError(f"Git blob mismatch: {source['local_path']}")
        checks.append({**source, "bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
                       "git_blob_matches": True})
    ledger = json.loads((root / "canonical/ledger.json").read_text())
    assessment = json.loads((root / "canonical/assessment.json").read_text())
    rows = ledger["milestones"]
    index = {row["id"]: row for row in rows}
    assert len(index) == len(rows) == assessment["milestone_count"] == 75
    assert sum(row["weight"] for row in rows) == assessment["total_points"] == 100
    totals = {
        route["id"]: sum(row["weight"] for row in rows
                         if row["routes"][route["id"]]["status"] == "complete")
        for route in ledger["routes"]
    }
    assert totals == assessment["route_scores"]
    frontier = [{"id": row["id"], "weight": row["weight"], "title": row["title"],
                 "status": row["routes"]["wilson_majorana"]["status"],
                 "dependencies": row["dependencies"]}
                for row in rows
                if row["routes"]["wilson_majorana"]["status"] != "complete"
                and all(index[dependency]["routes"]["wilson_majorana"]["status"] == "complete"
                        for dependency in row["dependencies"])]
    assert [(row["id"], row["weight"]) for row in frontier] == [("B08", 1), ("C14", 2)]
    receipt = {
        "status": "pass",
        "checked_at_utc": datetime.now(timezone.utc).isoformat(),
        "source_pin": registry["source_pin"],
        "route124_pin": registry["route124_pin"],
        "sources": checks,
        "map_version": ledger["map_version"],
        "assessed_main": ledger["assessed_main"],
        "milestone_count": len(rows),
        "total_points": sum(row["weight"] for row in rows),
        "recomputed_route_scores": totals,
        "main_only_route_scores_from_assessment": assessment["main_only_route_scores"],
        "wilson_uncompleted_frontier_with_complete_dependencies": frontier,
        "limitations": [
            "Recomputes recorded ledger statuses; does not validate their mathematical proofs.",
            "Source identity checks verify exactly the fetched Git blobs, not a current branch after the read.",
            "No score, criterion, issue, pull request or publication repository was modified.",
        ],
    }
    rendered = json.dumps(receipt, indent=2) + "\n"
    if args.output:
        args.output.write_text(rendered)
    print(json.dumps({"status": "pass", "source_files": len(checks),
                      "route_scores": totals, "wilson_frontier": frontier}, indent=2))


if __name__ == "__main__":
    main()
