#!/usr/bin/env python3
"""Read-only exact replay and immutable November-source/acceptance bindings.

This does not build the external Lean projects or certify physical tuning.
"""
import argparse
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import subprocess
import sys

PACKET = Path(__file__).resolve().parent
ROOT = PACKET.parents[4]
INPUT_COMMIT = "921a1441fc3c99e454e96e083ce8881ceb7313ac"
CHECKOUT_COMMITS = {
    "assessment_input": "6628e24b45b30b59b79c3093d7aa6bb2efc15138",
    "priority_input": "c926bd73b20bfa10a629bcedb10db691760f4741",
    "qcd": "53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7",
    "qcd_review": "9b2971888b9d525431bdb398ae2cb3ac33bf28e5",
    "chiral": "986dd35e0c0c930b90b0cd5886fb066ff7126be0",
    "chiral_review": "d90e1031fbd7cd06372bf359678e60bb92065533",
}
EXTERNAL_REPOSITORIES = {
    "qcd": "yang-mills-group/OpenAI-QCD-20261104",
    "qcd_review": "yang-mills-group/QCD",
    "chiral": "yang-mills-group/OpenAI-chiral-20261115",
    "chiral_review": "yang-mills-group/chiral",
}
PROGRAMS = {
    "negative/verify_complete_mass_boundary_normalization.py": (
        "negative/mass_boundary_normalization_receipt.json",
        ("primary_group_count",), 2),
    "source/verify_complete_source_active_kernel.py": (
        "source/verification_receipt.json",
        ("primary_method_group_count",), 2),
    "residual/verify_complete_signed_haar_contacts.py": (
        "residual/verification_receipt.json",
        ("primary_method_group_count",), 1),
    "november/mass/verify_fixed_reference_mass_calibration.py": (
        "november/mass/mass_calibration_receipt.json",
        ("primary_method_group_count",), 1),
    "november/current/verify_complete_majorana_axial_contacts.py": (
        "november/current/verification_receipt.json",
        ("primary_method_group_count",), 1),
}


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def check_entry(root, entry):
    relative = Path(entry["path"])
    assert not relative.is_absolute() and ".." not in relative.parts
    path = root / relative
    assert path.resolve().is_relative_to(root.resolve()), entry["path"]
    assert not path.is_symlink(), entry["path"]
    data = path.read_bytes()
    assert len(data) == entry["bytes"], (entry["path"], "bytes")
    assert sha256(data) == entry["sha256"], (entry["path"], "sha256")
    assert git_blob(data) == entry["git_blob"], (entry["path"], "git_blob")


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
    top = subprocess.run(["git", "-C", str(root), "rev-parse", "--show-toplevel"],
                         capture_output=True, text=True, check=False)
    if top.returncode or Path(top.stdout.strip()).resolve() != root.resolve():
        if required:
            raise RuntimeError("Required independent checkout unavailable: " + str(root))
        return None
    run = subprocess.run(["git", "-C", str(root), "rev-parse", "HEAD"],
                         capture_output=True, text=True, check=True)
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


def check_inputs(provenance, roots):
    seen = set()
    for entry in provenance["sources"]:
        key = (entry["root"], entry["path"])
        assert key not in seen, ("duplicate input", key)
        seen.add(key)
        check_entry(roots[entry["root"]], entry)
    return len(seen)


def check_registry_coverage(provenance):
    """Require the complete declared source union, allowing identical pins to deduplicate."""
    expected_external = set()
    repo_roots = {repo: name for name, repo in EXTERNAL_REPOSITORIES.items()}
    for registry, key in (
        ("november/mass/inputs/retrieved_pins.json", "sources"),
        ("november/transfer/source_registry.json", "sources"),
        ("november/current/source_registry.json", "external_sources"),
    ):
        rows = json.loads((PACKET / registry).read_text())[key]
        for row in rows:
            name = repo_roots[row["repository"]]
            assert row["commit"] == CHECKOUT_COMMITS[name]
            expected_external.add((name, row["repository"], row["commit"],
                                   row["original_path"], row["bytes"],
                                   row["sha256"], row["git_blob"]))
    actual_external = {
        (entry["root"], entry["repository"], entry["commit"], entry["path"],
         entry["bytes"], entry["sha256"], entry["git_blob"])
        for entry in provenance["sources"] if entry["root"] in EXTERNAL_REPOSITORIES
    }
    assert actual_external == expected_external, (
        "complete external registry coverage", expected_external ^ actual_external)

    expected_original = set()
    negative = json.loads((PACKET / "negative/inputs/retrieved_pins.json").read_text())
    for row in negative["inputs"]:
        expected_original.add((row["local_path"], row["bytes"], row["sha256"], row["git_blob"]))
    for registry, key in (
        ("source/source_registry.json", "sources"),
        ("residual/source_registry.json", "sources"),
        ("november/current/source_registry.json", "original_sources"),
    ):
        for row in json.loads((PACKET / registry).read_text())[key]:
            binding = {"path": row["path"], "bytes": row["bytes"],
                       "sha256": row["sha256"],
                       "git_blob": row.get("git_blob", row.get("git_blob_sha"))}
            if (ROOT / row["path"]).resolve().is_relative_to(PACKET):
                check_entry(ROOT, binding)
            else:
                expected_original.add(tuple(binding[key] for key in ("path", "bytes", "sha256", "git_blob")))
    actual_original = {(entry["path"], entry["bytes"], entry["sha256"], entry["git_blob"])
                       for entry in provenance["sources"] if entry["root"] == "repository"}
    assert actual_original == expected_original, (
        "complete original registry coverage", expected_original ^ actual_original)
    assert {entry["path"] for entry in provenance["sources"]
            if entry["root"] == "assessment_input"} == {
                "n1/milestones/assessment.json", "n1/milestones/ledger.json"}
    assert {entry["path"] for entry in provenance["sources"]
            if entry["root"] == "priority_input"} == {
                "AGENTS.md", "NOVEMBER-CONSTRUCTION-PRIORITY.md"}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--assessment-input-root", type=Path, required=True)
    parser.add_argument("--priority-input-root", type=Path, required=True)
    parser.add_argument("--external-inputs-root", type=Path, required=True)
    parser.add_argument("--expected-research-commit")
    parser.add_argument("--require-checkouts", action="store_true")
    args = parser.parse_args()
    roots = {"repository": ROOT,
             "assessment_input": args.assessment_input_root.resolve(),
             "priority_input": args.priority_input_root.resolve()}
    for name in ("qcd", "qcd_review", "chiral", "chiral_review"):
        roots[name] = (args.external_inputs_root / name).resolve()

    manifest_bytes = (PACKET / "verification_manifest.json").read_bytes()
    manifest = json.loads(manifest_bytes)
    provenance = json.loads((PACKET / "input_provenance.json").read_text())
    review = json.loads((PACKET / "reviews/final_acceptance_receipt.json").read_text())
    assert provenance["research_input_commit"] == INPUT_COMMIT
    assert provenance["checkout_commits"] == CHECKOUT_COMMITS
    count = check_frozen(manifest)
    input_count = check_inputs(provenance, roots)
    check_registry_coverage(provenance)
    heads = {name: checkout(path, args.require_checkouts) for name, path in roots.items()}
    for name, commit in CHECKOUT_COMMITS.items():
        if heads[name] is not None:
            assert heads[name] == commit, (name, heads[name], commit)
    if args.require_checkouts:
        assert args.expected_research_commit, "Expected research head is required in hosted replay"
    if args.expected_research_commit:
        assert heads["repository"] == args.expected_research_commit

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
    reviewed = review["reviewed_artifacts"] + [review["mathematical_review"]]
    assert len({entry["path"] for entry in reviewed}) == len(reviewed)
    for entry in reviewed:
        assert (ROOT / entry["path"]).resolve().is_relative_to(PACKET)
        check_entry(ROOT, entry)

    actual_programs = {program["path"]: (program["receipt"], tuple(program["group_path"]),
                                          program["exact_groups"])
                       for program in manifest["programs"]}
    assert len(manifest["programs"]) == len(PROGRAMS)
    assert actual_programs == PROGRAMS
    replays = []
    for program in manifest["programs"]:
        run = subprocess.run([sys.executable, "-I", "-B", str(PACKET / program["path"])],
                             cwd=ROOT, capture_output=True, check=False)
        if run.returncode:
            raise RuntimeError(program["path"] + "\n" + (run.stdout + run.stderr).decode())
        assert run.stdout == (PACKET / program["receipt"]).read_bytes(), program["path"]
        value = json.loads(run.stdout)
        assert value["status"].lower() in {"passed", "pass"}
        for key in program["group_path"]:
            value = value[key]
        assert value == program["exact_groups"], program["path"]
        replays.append({"program": program["path"], "exact_groups": value,
                        "receipt_sha256": sha256(run.stdout)})

    assert check_frozen(manifest) == count
    assert check_inputs(provenance, roots) == input_count
    assert (PACKET / "verification_manifest.json").read_bytes() == manifest_bytes
    assert {name: checkout(path, args.require_checkouts) for name, path in roots.items()} == heads
    print(json.dumps({
        "status": "passed",
        "research_input_commit": INPUT_COMMIT,
        "output_checkout": heads["repository"],
        "input_checkouts": {name: heads[name] for name in CHECKOUT_COMMITS},
        "canonical_assessment_commit": CHECKOUT_COMMITS["assessment_input"],
        "priority_instruction_commit": CHECKOUT_COMMITS["priority_input"],
        "frozen_files": count,
        "immutable_input_bindings": input_count,
        "external_source_bindings": sum(entry["root"] in {"qcd", "qcd_review", "chiral", "chiral_review"}
                                        for entry in provenance["sources"]),
        "primary_exact_groups": sum(program["exact_groups"] for program in manifest["programs"]),
        "replays": replays,
        "reviewed_score": "1012/25",
        "requested_target": "203/5",
        "new_completion_credit": "0",
        "negative_lower_supplier_established": False,
        "admissible_critical_or_residual_sequence_established": False,
        "physical_haar_integral_numerically_evaluated": False,
        "external_lean_build_replayed": False,
        "verification_scope": "Exact algebra, original source/normalization proofs, pinned November hypothesis tests, and attributed review; physical tuning remains open"
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
