"""Replay the B08.1 overlap award on the ledger and proof files assessed in PR 320."""

import argparse
from fractions import Fraction
import importlib.util
import json
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
ROUTE = "adjoint_overlap"
MAIN = "80ba820edd50aa6db812c763453a0e2443e43c0b"
BASE_LEDGER = "0e11a9da2ace218beba985fdaf6dca46a75d5057"
PROOF_DIR = "n1/research/overlap_adjoint_20261205/"
SOURCES = {
    "ward_mass_response.md": ("bfeb3590a2e32586bb552a71563ea9ea547b0acd", "proof_note",
                              "Original Ward quotient, thermal physical scaling and complete finite response."),
    "ward_mass_denominator_patches.md": ("0cc1b38a7d200f061d327672fd5fe32d018522dd", "proof_note",
                                        "Contrasting determinant signs on two invariant restricted ensembles."),
    "check_ward_mass_response.py": ("76e412e4ec6a94d73991c38c30bc5e3df4dd72c0", "verification_script",
                                   "Seven thermal kernels, mass-reflection signs and exact Cartan rows."),
    "ward_mass_scope_review.md": ("fc1c39faf64bc4b5cce671e96d3e1a71420d1e04", "scope_review",
                                 "Separate internal review of all three B08.1 clauses and restricted signs."),
}
spec = importlib.util.spec_from_file_location("milestones", HERE / "manage.py")
manager = importlib.util.module_from_spec(spec)
spec.loader.exec_module(manager)


def git(*args):
    return subprocess.check_output(["git", *args], cwd=HERE)


def build():
    ledger_ref = MAIN + ":n1/milestones/ledger.json"
    if git("rev-parse", ledger_ref).decode().strip() != BASE_LEDGER:
        raise ValueError("Incorrect input ledger")
    ledger = json.loads(git("show", ledger_ref), parse_float=Fraction)
    before = manager.assess(ledger)
    group = next(row for row in ledger["milestones"] if row["id"] == "B08")
    leaf, weight = next((part, weight) for part, weight in manager.atomic_entries(group)
                        if part["id"] == "B08.1")
    if leaf["routes"][ROUTE]["status"] != "open" or weight != Fraction(1, 5):
        raise ValueError("Incorrect B08.1 input state or weight")
    refs = []
    for name, (pin, kind, scope) in SOURCES.items():
        path = PROOF_DIR + name
        key = MAIN + ":" + path
        if git("rev-parse", key).decode().strip() != pin:
            raise ValueError("Incorrect merged evidence: " + path)
        refs.append(dict(source=key, sections="Entire file", scope=scope))
        ledger["evidence"].append(dict(id=key, path=path, commit=MAIN, blob_sha=pin,
            availability="assessed_main", pull_request=320, kind=kind,
            url="https://github.com/" + ledger["repository"] + "/blob/" + MAIN + "/" + path))
    summary = ("The two-spin overlap Ward mass has a complete normalized finite-regulator "
               "response and a vanishing numerator at zero bare mass. Its full determinant "
               "still requires conditioning.")
    leaf["routes"][ROUTE] = dict(status="complete", closure_note=summary, closure_evidence=refs,
        hypothesis_checks=["Untwisted thermal box with 6 dividing N, original clover, t=N/3, "
                           "positive beta, full Grassmann and Haar integrations, and nonzero fitted determinant."],
        excluded_claims=["The two invariant restricted determinant signs supply no full-law margin."],
        next_action="Bound the two unrestricted massless readings on a common coupling family.")
    leaf["evidence"].extend(refs)
    group["routes"][ROUTE]["status"] = "partial"
    group["routes"][ROUTE]["closure_note"] = summary
    group["routes"][ROUTE]["closure_evidence"].extend(refs)
    group["routes"][ROUTE]["next_action"] = leaf["routes"][ROUTE]["next_action"]
    ledger["main_evidence_commits"].append(MAIN)
    ledger["assessed_main"] = MAIN
    ledger["assessed_main_tree"] = git("rev-parse", MAIN + "^{tree}").decode().strip()
    ledger["route_assessment_scopes"][ROUTE].update(assessed_main=MAIN, latest_scope_review_commit=MAIN)
    ledger["review_scope"] += " PR #320 separately reviews the overlap B08.1 physical Ward prescription."
    ledger["assessment_updates"].append(dict(commit=MAIN,
        previous_assessment="2a9ced296e7f9d37f23789c549d68f7b538ed243",
        change_type="reviewed_overlap_B08_1_physical_response", summary=summary,
        route_point_deltas_rational={r: manager.rational_record(weight if r == ROUTE else 0)
                                     for r in before["route_scores"]},
        accounting_only_point_deltas_rational={r: manager.rational_record(0) for r in before["route_scores"]},
        completed_route_atoms=[ROUTE + ":B08.1"]))
    errors = manager.validate(ledger)
    if errors:
        raise ValueError(errors)
    after = manager.assess(ledger)
    for field in ("route_scores", "main_only_route_scores"):
        expected = dict(before[field])
        expected[ROUTE] += weight
        if after[field] != expected:
            raise ValueError("Incorrect increment in " + field)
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
