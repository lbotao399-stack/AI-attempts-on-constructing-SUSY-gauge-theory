#!/usr/bin/env python3
"""Read-only replay and byte validation of the explicit endpoint packet."""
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


def check_frozen(manifest):
    expected = {entry["path"] for entry in manifest["files"]}
    actual = {p.relative_to(PACKET).as_posix() for p in PACKET.rglob("*")
              if p.is_file() and p.name != "verification_manifest.json"}
    assert expected == actual, ("packet inventory", sorted(expected ^ actual))
    assert len(expected) == len(manifest["files"])
    for entry in manifest["files"]:
        data = (PACKET / entry["path"]).read_bytes()
        assert len(data) == entry["bytes"], entry["path"]
        assert sha256(data) == entry["sha256"], entry["path"]
    entry = manifest["workflow"]
    data = (ROOT / entry["path"]).read_bytes()
    assert len(data) == entry["bytes"] and sha256(data) == entry["sha256"]
    return len(expected)


def checkout(root, required):
    run = subprocess.run(["git", "-C", str(root), "rev-parse", "HEAD"],
                         capture_output=True, text=True, check=False)
    if run.returncode:
        if required:
            raise RuntimeError("Required checkout unavailable: " + str(root))
        return None
    return run.stdout.strip()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--external-input-root", type=Path, required=True)
    parser.add_argument("--assessment-input-root", type=Path, required=True)
    parser.add_argument("--require-checkouts", action="store_true")
    args = parser.parse_args()
    roots = {"repository": ROOT,
             "external_input": args.external_input_root.resolve(),
             "assessment_input": args.assessment_input_root.resolve()}
    manifest = json.loads((PACKET / "verification_manifest.json").read_text())
    provenance = json.loads((PACKET / "input_provenance.json").read_text())
    review = json.loads((PACKET / "reviews/positive_endpoint_acceptance_receipt.json").read_text())
    count = check_frozen(manifest)
    for entry in provenance["sources"]:
        data = (roots[entry["root"]] / entry["path"]).read_bytes()
        assert len(data) == entry["bytes"], entry["path"]
        assert git_blob(data) == entry["git_blob"], entry["path"]
    heads = {name: checkout(path, args.require_checkouts) for name, path in roots.items()}
    if heads["external_input"] is not None:
        assert heads["external_input"] == provenance["external_input_commit"]
    if heads["assessment_input"] is not None:
        assert heads["assessment_input"] == provenance["input_commit"]
    assert review["accepted_atom"] == "wilson_majorana:B08.3.4"
    assert review["status"] == "accepted"
    assert review["input_commit"] == provenance["input_commit"]
    ledger_inputs = [entry for entry in provenance["sources"]
                     if entry["root"] == "assessment_input"
                     and entry["path"] == "n1/milestones/ledger.json"]
    assert len(ledger_inputs) == 1
    assert review["canonical_input_ledger_blob"] == ledger_inputs[0]["git_blob"]
    for entry in (review["reviewed_artifacts"]
                  + [review["mathematical_review"], review["scope_and_mass_domain_audit"]]):
        data = (PACKET / entry["path"]).read_bytes()
        assert len(data) == entry["bytes"], entry["path"]
        assert sha256(data) == entry["sha256"], entry["path"]
        assert git_blob(data) == entry["git_blob"], entry["path"]
    assert review["critical_cap_retained"] is True
    assert review["all_other_atomic_statuses_unchanged"] is True
    assert review["already_credited_atom_reawarded"] is False
    assert Fraction(review["reviewed_input_score"]) == Fraction(1011, 25)
    assert Fraction(review["new_completion_credit"]) == Fraction(1, 25)
    assert Fraction(review["reviewed_output_score"]) == Fraction(1012, 25)
    assert (Fraction(review["reviewed_input_score"]) + Fraction(review["new_completion_credit"])
            == Fraction(review["reviewed_output_score"]))
    replays = []
    for program in manifest["programs"]:
        run = subprocess.run([sys.executable, "-I", "-B", str(PACKET / program["path"])],
                             cwd=ROOT, capture_output=True, check=False)
        if run.returncode:
            raise RuntimeError(program["path"] + "\n" + (run.stdout + run.stderr).decode())
        assert run.stdout == (PACKET / program["receipt"]).read_bytes(), program["path"]
        result = json.loads(run.stdout)
        value = result
        for key in program["group_path"]:
            value = value[key]
        assert value == program["exact_groups"], program["path"]
        replays.append({"program": program["path"], "exact_groups": value,
                        "receipt_sha256": sha256(run.stdout)})
    assert check_frozen(manifest) == count
    print(json.dumps({
        "status": "passed",
        "input_commit": provenance["input_commit"],
        "output_checkout": heads["repository"],
        "assessment_input_checkout": heads["assessment_input"],
        "external_input_checkout": heads["external_input"],
        "frozen_files": count,
        "original_input_blobs": len(provenance["sources"]),
        "primary_exact_groups": sum(p["exact_groups"] for p in manifest["programs"]),
        "replays": replays,
        "accepted_atom": review["accepted_atom"],
        "reviewed_score": review["reviewed_output_score"],
        "new_completion_credit": review["new_completion_credit"],
        "positive_upper_supplier_established": True,
        "negative_lower_supplier_established": False,
        "admissible_critical_or_residual_sequence_established": False,
        "physical_haar_integral_numerically_evaluated": False,
        "verification_scope": "Exact finite algebra and source-byte consistency; analytic acceptance is separately attributed"
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
