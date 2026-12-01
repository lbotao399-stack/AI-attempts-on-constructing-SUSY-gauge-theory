#!/usr/bin/env python3
"""Read-only exact replay; bounded results do not certify physical tuning."""
import argparse
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import subprocess
import sys

PACKET = Path(__file__).resolve().parent
ROOT = PACKET.parents[4]


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def check_entry(root, entry):
    data = (root / entry["path"]).read_bytes()
    assert len(data) == entry["bytes"], entry["path"]
    assert sha256(data) == entry["sha256"], entry["path"]
    if "git_blob" in entry:
        assert git_blob(data) == entry["git_blob"], entry["path"]


def check_frozen(manifest):
    expected = {entry["path"] for entry in manifest["files"]}
    actual = {path.relative_to(PACKET).as_posix() for path in PACKET.rglob("*")
              if path.is_file()
              and path.relative_to(PACKET).as_posix() != "verification_manifest.json"}
    assert expected == actual, ("packet inventory", sorted(expected ^ actual))
    assert len(expected) == len(manifest["files"])
    for entry in manifest["files"]:
        check_entry(PACKET, entry)
    check_entry(ROOT, manifest["workflow"])
    return len(expected)


def checkout(root, required):
    run = subprocess.run(["git", "-C", str(root), "rev-parse", "HEAD"],
                         capture_output=True, text=True, check=False)
    if run.returncode:
        if required:
            raise RuntimeError("Required checkout unavailable: " + str(root))
        return None
    return run.stdout.strip()


def atomic_record(value, identifier):
    matches = []
    if isinstance(value, dict):
        if value.get("id") == identifier and "routes" in value:
            matches.append(value)
        for item in value.values():
            matches.extend(atomic_record(item, identifier))
    elif isinstance(value, list):
        for item in value:
            matches.extend(atomic_record(item, identifier))
    return matches


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--assessment-input-root", type=Path, required=True)
    parser.add_argument("--require-checkouts", action="store_true")
    args = parser.parse_args()
    roots = {"repository": ROOT,
             "assessment_input": args.assessment_input_root.resolve()}
    manifest = json.loads((PACKET / "verification_manifest.json").read_text())
    provenance = json.loads((PACKET / "input_provenance.json").read_text())
    review = json.loads((PACKET / "reviews/negative_mass_and_selector_review_receipt.json").read_text())
    count = check_frozen(manifest)
    for entry in provenance["sources"]:
        check_entry(roots[entry["root"]], entry)
    heads = {name: checkout(path, args.require_checkouts) for name, path in roots.items()}
    if heads["assessment_input"] is not None:
        assert heads["assessment_input"] == provenance["canonical_assessment_commit"]

    assessment = json.loads((roots["assessment_input"] / "n1/milestones/assessment.json").read_text())
    ledger = json.loads((roots["assessment_input"] / "n1/milestones/ledger.json").read_text())
    score = assessment["route_scores_rational"]["wilson_majorana"]
    assert Fraction(score["numerator"], score["denominator"]) == Fraction(1012, 25)
    assert assessment["map_version"] == ledger["map_version"] == "1.5.0"
    assert assessment["milestone_count"] == 75 and assessment["atomic_gate_count"] == 86
    for identifier, expected_status in (("B08.3.3", "open"),
                                        ("B08.3.4", "complete"),
                                        ("B08.3.5", "open")):
        matches = atomic_record(ledger["milestones"], identifier)
        assert len(matches) == 1, identifier
        assert matches[0]["routes"]["wilson_majorana"]["status"] == expected_status

    assert review["status"] == "accepted_bounded_results_only"
    assert Fraction(review["reviewed_input_score"]) == Fraction(1012, 25)
    assert Fraction(review["new_completion_credit"]) == 0
    assert Fraction(review["reviewed_output_score"]) == Fraction(1012, 25)
    assert review["negative_lower_supplier_established"] is False
    assert review["admissible_critical_or_residual_sequence_established"] is False
    for entry in review["reviewed_artifacts"] + [review["mathematical_review"]]:
        assert (ROOT / entry["path"]).resolve().is_relative_to(PACKET)
        check_entry(ROOT, entry)

    expected_programs = {
        "negative/verify_complete_negative_mass_square_and_source_sewing.py": (
            "negative/negative_mass_square_and_source_sewing_receipt.json",
            ("primary_group_count",), 2),
        "residual/verify_rootwise_selector_and_source_kernel.py": (
            "residual/verification_receipt.json",
            ("primary_method_group_count",), 2),
    }
    assert len(manifest["programs"]) == len(expected_programs)
    assert {program["path"]: (program["receipt"], tuple(program["group_path"]),
                              program["exact_groups"])
            for program in manifest["programs"]} == expected_programs
    replays = []
    for program in manifest["programs"]:
        run = subprocess.run([sys.executable, "-I", "-B", str(PACKET / program["path"])],
                             cwd=ROOT, capture_output=True, check=False)
        if run.returncode:
            raise RuntimeError(program["path"] + "\n" + (run.stdout + run.stderr).decode())
        assert run.stdout == (PACKET / program["receipt"]).read_bytes(), program["path"]
        value = json.loads(run.stdout)
        for key in program["group_path"]:
            value = value[key]
        assert value == program["exact_groups"], program["path"]
        replays.append({"program": program["path"], "exact_groups": value,
                        "receipt_sha256": sha256(run.stdout)})
    assert check_frozen(manifest) == count
    print(json.dumps({
        "status": "passed",
        "research_input_commit": provenance["research_input_commit"],
        "output_checkout": heads["repository"],
        "canonical_assessment_commit": provenance["canonical_assessment_commit"],
        "assessment_input_checkout": heads["assessment_input"],
        "frozen_files": count,
        "original_input_blobs": len(provenance["sources"]),
        "primary_exact_groups": sum(p["exact_groups"] for p in manifest["programs"]),
        "replays": replays,
        "reviewed_score": "1012/25",
        "requested_target": "203/5",
        "new_completion_credit": "0",
        "negative_lower_supplier_established": False,
        "admissible_critical_or_residual_sequence_established": False,
        "physical_haar_integral_numerically_evaluated": False,
        "verification_scope": "Exact finite algebra and immutable input/review bindings; the physical tuning premise is unproved"
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
