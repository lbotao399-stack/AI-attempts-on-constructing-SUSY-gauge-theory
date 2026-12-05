"""Reproduce PR 325's reviewed B08.2, direct B08.3, and B08.4 overlap awards."""

import argparse
from fractions import Fraction
import importlib.util
import json
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("milestones", HERE / "manage.py")
manager = importlib.util.module_from_spec(spec)
spec.loader.exec_module(manager)
MERGE = "f5a70c8095f2c7d8b055e1ace2926872500021e4"
BASE = "ce50b6b33b165eabd3f683f7c0987aaa98b5963c"
ROUTE = "adjoint_overlap"
SOURCES = {
    "ward_mass_compact_residue.md": ("07ae48c4ee037b91b210932b6d5b2c05734268b9", "proof_note"),
    "ward_mass_thermal_signs.md": ("9f793a490aa6be6d54071f1882c6fe4d77d57d98", "proof_note"),
    "ward_mass_calibrated_domains.md": ("847d363ac6a1bc8c273dcc58bf1f90abe32a4275", "proof_note"),
    "check_ward_mass_compact_residue.py": ("3530ca9f24ba01bc737d5dae8b7e6358a44143a8", "verification_script"),
    "ward_mass_domain_review.md": ("ce993e586e8e3fd164be31aedf70f20e5abb9fa4", "scope_review"),
    "ward_mass_calibration_review.md": ("8d34f44ede16e09f7d9f182c74fc37f1fd919861", "scope_review"),
}
CLAIMS = {
    "B08.2": "The original normalized physical determinant has a computable positive absolute lower bound on a complex neighborhood of each actual critical mass, on one common bare coupling family.",
    "B08.3": "The full original B08.3 direct alternative holds: at every permitted cutoff the actual normalized two-spin Ward mass has an admissible exact root at bare mass zero on the specified common coupling family.",
    "B08.4": "Zero additive shift and the same constructive bare family give an identically vanishing physical Ward mass for every permitted cutoff and fixed physical side length.",
}
GATES = ("B08.2.1", "B08.2.2.1", "B08.2.2.2", "B08.3.1", "B08.3.2", "B08.3.3",
         "B08.3.4", "B08.3.5", "B08.3.6", "B08.4")
NEXT = "Prove uniform critical source estimates and identify the mass term in the complete renormalized local action (B08.5)."


def git(*args):
    return subprocess.check_output(["git", *args], cwd=HERE)


def build():
    input_ref = MERGE + ":n1/milestones/ledger.json"
    if git("rev-parse", input_ref).decode().strip() != "cd7cac793999bb15999859f902ad17de84ef4c99":
        raise ValueError("Incorrect input ledger")
    ledger = json.loads(git("show", input_ref), parse_float=Fraction)
    before = manager.assess(ledger)
    group = next(x for x in ledger["milestones"] if x["id"] == "B08")
    refs = {}
    for filename, (blob, kind) in SOURCES.items():
        path = "n1/research/overlap_adjoint_20261205/" + filename
        key = MERGE + ":" + path
        if git("rev-parse", key).decode().strip() != blob:
            raise ValueError("Published evidence differs: " + path)
        ledger["evidence"].append(dict(id=key, path=path, commit=MERGE, blob_sha=blob,
            availability="assessed_main", pull_request=325, kind=kind,
            url="https://github.com/" + ledger["repository"] + "/blob/" + MERGE + "/" + path))
        refs[filename] = dict(source=key, sections="Full calculation and stated domain", scope=kind)
    full = list(refs.values())
    for part, _ in manager.part_entries(group):
        portion = ".".join(part["id"].split(".")[:2])
        if portion not in CLAIMS:
            continue
        if part["routes"][ROUTE]["status"] == "complete":
            raise ValueError("Duplicate credit for " + part["id"])
        notes = [refs["ward_mass_compact_residue.md"], refs["ward_mass_calibrated_domains.md"],
                 refs["ward_mass_calibration_review.md"]]
        if part["id"] in CLAIMS:
            notes = full
        part["routes"][ROUTE] = dict(status="complete", closure_note=CLAIMS[portion],
            closure_evidence=notes, hypothesis_checks=["The original untwisted AP prescription, t=N/3, "
            "all 6-divisible N>=6 and one computably selected K0 in [1,2], including the physical m=0 point."],
            excluded_claims=["The result does not select a preassigned terminal coupling or identify a renormalized local soft-mass coefficient."],
            next_action=NEXT)
        part["evidence"].extend(notes)
    summary = "Complete original bare-RC mass conditioning, direct per-regulator tuning and common trajectory for the adjoint overlap route."
    parent = group["routes"][ROUTE]
    parent.update(closure_note=summary, next_action=NEXT, remaining_condition=NEXT)
    parent["closure_evidence"].extend(full)
    atoms = [(part["id"], weight) for part, weight in manager.atomic_entries(group) if part["id"] in GATES]
    delta = sum(w for _, w in atoms)
    if tuple(key for key, _ in atoms) != GATES or delta != Fraction(3, 5):
        raise ValueError("Incorrect atomic scope or weights")
    ledger["main_evidence_commits"].append(MERGE)
    ledger["assessed_main"] = MERGE
    ledger["assessed_main_tree"] = git("rev-parse", MERGE + "^{tree}").decode().strip()
    ledger["route_assessment_scopes"][ROUTE].update(assessed_main=MERGE, latest_scope_review_commit=MERGE)
    ledger["review_scope"] += " PR #325 reviews overlap B08.2, direct B08.3 and B08.4 on the original physical RC."
    ledger["assessment_updates"].append(dict(commit=MERGE, previous_assessment=BASE,
        change_type="reviewed_overlap_B08_regular_massless_family", summary=summary,
        route_point_deltas_rational={r: manager.rational_record(delta if r == ROUTE else 0)
                                     for r in before["route_scores"]},
        accounting_only_point_deltas_rational={r: manager.rational_record(0) for r in before["route_scores"]},
        completed_route_atoms=[ROUTE + ":" + key for key in GATES]))
    errors = manager.validate(ledger)
    if errors:
        raise ValueError(errors)
    after = manager.assess(ledger)
    for field in ("route_scores", "main_only_route_scores"):
        expected = dict(before[field])
        expected[ROUTE] += delta
        if expected != after[field]:
            raise ValueError("Unexpected score " + field)
    return ledger


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output_dir", type=Path)
    args = parser.parse_args()
    args.output_dir.mkdir(parents=True, exist_ok=True)
    if any(args.output_dir.iterdir()):
        parser.error("Choose an empty output directory.")
    result = build()
    for name, content in {"ledger.json": manager.exact_json(result, indent=2) + "\n",
                          **manager.products(result)}.items():
        (args.output_dir / name).write_text(content, encoding="utf-8")
