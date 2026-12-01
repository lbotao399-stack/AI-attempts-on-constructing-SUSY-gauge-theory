#!/usr/bin/env python3
"""Check this bounded audit's artifacts and receipts; do not execute Lean.

This is a provenance/integration check, not an analytic proof or a full
upstream verification. Use the two finite verifiers and replay runners for
their separately stated mathematical and compilation scopes.
"""

import argparse
import hashlib
import json
from pathlib import Path


ROOT = Path(__file__).resolve().parent
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def require(condition, message):
    if not condition:
        raise SystemExit("FAIL: " + message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read_json(path):
    return json.loads(path.read_text(encoding="utf-8"))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream", type=Path,
                        help="Optionally recheck the 23 inspected upstream files")
    args = parser.parse_args()
    manifest = read_json(ROOT / "verification_manifest.json")
    require(manifest["task"] == "october-rg-inheritance-audit", "wrong task")
    rows = manifest["files"]
    declared = set()
    for row in rows:
        rel = Path(row["path"])
        require(not rel.is_absolute() and ".." not in rel.parts, "unsafe path")
        require(row["path"] not in declared, "duplicate manifest path")
        declared.add(row["path"])
        path = ROOT / rel
        require(path.is_file() and not path.is_symlink(), str(rel) + " missing")
        require(path.stat().st_size == row["bytes"], str(rel) + " length")
        require(digest(path) == row["sha256"], str(rel) + " SHA-256")
    actual = {p.relative_to(ROOT).as_posix() for p in ROOT.rglob("*")
              if p.is_file() and p.name != "verification_manifest.json"}
    require(actual == declared, "manifest file set differs from packet")

    targeted = read_json(ROOT / "replay/targeted_run/result.json")
    require(targeted["status"] == "passed", "targeted compilation receipt")
    require(not targeted["source_build_present_at_start"], "fresh-build receipt")
    require(len(targeted["project_modules"]) == 39, "project-module scope")
    require(len(targeted["dependency_revisions"]) == 9, "dependency-pin count")
    require(len(targeted["upstream_axioms"]) == 7, "upstream declaration scope")
    require(len(targeted["majorana_axioms"]) == 2, "Majorana declaration scope")
    require(targeted["upstream_commit"] == manifest["inputs"]["october_archive"],
            "upstream pin")
    require(targeted["majorana_input_commit"] == manifest["inputs"]["pr53"],
            "PR53 pin")
    for phase in ("integrity_before", "integrity_after"):
        require(targeted[phase]["passed"], phase)
        require(targeted[phase]["manifest_entries_checked"] == 9507,
                phase + " manifest scope")
    for command in targeted["commands"]:
        require(command["exit_code"] == 0, "compiler command failed")
        require(digest(ROOT / "replay/targeted_run" / command["log"])
                == command["log_sha256"], "compiler log SHA-256")
    require(digest(ROOT / "replay/TargetedKernel.lean")
            == targeted["audit_source_sha256"], "targeted Lean source")
    require(digest(ROOT / "replay/run_targeted.py")
            == targeted["runner_sha256"], "targeted runner")

    scalar = read_json(ROOT / "replay/scalar_root_run/result.json")
    require(scalar["status"] == "passed" and scalar["exit_code"] == 0,
            "adapted scalar compilation")
    require(len(scalar["axiom_reports"]) == 6, "adapted scalar scope")
    require(digest(ROOT / "replay/scalar_root_run/ScalarRootReplay.lean")
            == scalar["generated_sha256"], "adapted scalar source")
    require(digest(ROOT / "replay/scalar_root_run/scalar_root.log")
            == scalar["log_sha256"], "scalar compiler log")
    require(digest(ROOT / "replay/run_scalar_root.py")
            == scalar["runner_sha256"], "scalar runner")
    reports = [targeted["upstream_axioms"], targeted["majorana_axioms"],
               scalar["axiom_reports"]]
    for report in reports:
        for name, axioms in report.items():
            require(set(axioms) == ALLOWED_AXIOMS, "axioms of " + name)

    for script, certificate in (
        ("verify_signed_reset.py", "signed_reset_certificate.json"),
        ("symmetry/verify_symmetry.py", "symmetry/certificate.json"),
    ):
        require(read_json(ROOT / certificate)["script_sha256"]
                == digest(ROOT / script), script + " certificate version")
    patch = read_json(ROOT / "patches/pr53_beta_normalization_check.json")
    require(patch["status"] == "PASS", "patch check receipt")
    require(digest(ROOT / patch["patch"]["path"]) == patch["patch"]["sha256"],
            "normalization patch version")
    require(all(c["exit_code"] == 0 for c in patch["commands"]),
            "patch command receipt")
    for reviewed in manifest["reviewed_artifacts"]:
        require(digest(ROOT / reviewed["path"]) == reviewed["sha256"],
                reviewed["path"] + " reviewed snapshot")
        require((ROOT / reviewed["review"]).is_file(), "missing distinct review")

    source = read_json(ROOT / "source_audit.json")
    require(source["cross_repository_comparison"]
            == {"submission_files": 9508, "missing": 0, "changed": 0},
            "archive-comparison receipt")
    require(source["integrity_receipt"]["status"] == "passed",
            "official integrity receipt")
    checked_upstream = 0
    if args.upstream:
        for row in source["source_contracts"]:
            path = args.upstream / row["path"]
            require(path.is_file(), row["path"] + " not supplied")
            require(digest(path) == row["sha256"], row["path"] + " changed")
            require(path.stat().st_size == row["bytes"], row["path"] + " length")
            checked_upstream += 1
    print(json.dumps({
        "status": "PASS", "packet_files_checked": len(rows),
        "recorded_unchanged_declarations": 9,
        "recorded_import_adapted_declarations": 6,
        "upstream_source_files_checked_now": checked_upstream,
        "scope": "Artifact hashes and recorded receipts only; no Lean execution or analytic proof."
    }, sort_keys=True))


if __name__ == "__main__":
    main()
