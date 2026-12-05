#!/usr/bin/env python3
"""Apply exactly the independently reviewed overlap C11/C12/C13 proof increment.

Immutable baseline 151/5; unchanged map 1.6.0; exact Fraction arithmetic.
The publication manifest is created only after the research has been merged.
Open PR268 suppliers remain explicit open-PR closure evidence, so old and
new main-only availability is not silently upgraded.
"""

from argparse import ArgumentParser
from copy import deepcopy
from fractions import Fraction
from hashlib import sha1, sha256
from pathlib import Path
import importlib.util
import json
import re

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("overlap_uv_manager", HERE / "manage.py")
manager = importlib.util.module_from_spec(spec)
spec.loader.exec_module(manager)

BASELINE_BLOB = "3bae03f50b7c396e677c6d32aaa4887ad47d7a6f"
PREVIOUS_ASSESSMENT = "6efdd39587b3e389dc55120e251261527efd5f2a"
CRITERION_BLOB = "0e11a9da2ace218beba985fdaf6dca46a75d5057"
CRITERION_COMMIT = "2a9ced296e7f9d37f23789c549d68f7b538ed243"
ROUTE = "adjoint_overlap"
GATES = ("C11", "C12", "C13")
PREFIX = "n1/research/overlap_adjoint_20261205/continuation40/uv/"
DONOR_PREFIX = "n1/research/openai_november_reproduction_20261201/overlap/"
DONOR_COMMIT = "1d383577891aae0fb515c86c5817da9657528b94"
OLD_SCORES = {"native_original": 25, "native_corners": 26,
              "wilson_majorana": Fraction(1012, 25), ROUTE: Fraction(151, 5)}
OLD_MAIN = {"native_original": 20, "native_corners": 21,
            "wilson_majorana": 0, ROUTE: Fraction(111, 5)}


def need(condition, message):
    if not condition:
        raise ValueError(message)


def blob(raw):
    return sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def build(base_raw, publication, proof_root, donor_root, criterion_raw):
    need(blob(base_raw) == BASELINE_BLOB, "Wrong or already-updated baseline bytes.")
    before = json.loads(base_raw, parse_float=Fraction)
    need(blob(criterion_raw) == CRITERION_BLOB, "Wrong frozen scientific criterion ledger bytes.")
    criterion = json.loads(criterion_raw, parse_float=Fraction)
    need(before["map_version"] == "1.6.0", "Wrong rubric.")
    need(not manager.validate(before), "Invalid baseline ledger.")
    baseline = manager.assess(before)
    need(baseline["route_scores"] == OLD_SCORES, "Unexpected baseline route scores.")
    need(baseline["main_only_route_scores"] == OLD_MAIN, "Unexpected main-only baseline.")
    need(baseline["milestone_count"] == 75 and baseline["atomic_gate_count"] == 86,
         "Unexpected frozen map size.")
    need(publication["repository"] == before["repository"], "Wrong publication repository.")
    need(publication["baseline_assessment_commit"] == PREVIOUS_ASSESSMENT,
         "Wrong assessment publication pin.")
    need(publication["baseline_ledger_blob"] == BASELINE_BLOB, "Wrong baseline manifest pin.")
    need(publication["research_pull_request"] == 321 and publication["research_merged"] is True,
         "Research must be published and merged before scoring.")
    merged = publication["research_merge_commit"]
    need(re.fullmatch(r"[0-9a-f]{40}", merged) is not None
         and re.fullmatch(r"[0-9a-f]{40}", publication["research_merge_tree"]) is not None,
         "Missing immutable merged research pins.")

    review_11_13 = json.loads((proof_root / PREFIX / "independent_C11_C13_scope_receipt.json").read_text())
    review_12 = json.loads((proof_root / PREFIX / "independent_C12_scope_receipt.json").read_text())
    reviewer = "ChatGPT GPT-6 Astra Pro /root/current_basis"
    for review in (review_11_13, review_12):
        need(review["reviewer"] == reviewer and review["route"] == ROUTE
             and review["map_version"] == "1.6.0", "Wrong scientific reviewer or route.")
        authors = review.get("authors_reviewed", [review.get("author_reviewed")])
        need(reviewer not in authors and "ChatGPT GPT-6 Astra Pro /root/overlap_audit" in authors,
             "Review is not distinct from the integration/complement author.")
        need(review["criterion_ledger_commit"] == CRITERION_COMMIT,
             "Scientific criterion bytes have the wrong publication pin.")
        need(review["criterion_assessed_main"] == criterion["assessed_main"],
             "Scientific criterion record has a different assessed research scope.")
        need(review["supplier_input"] == DONOR_COMMIT, "Scientific supplier commit changed.")
        seen = set()
        for item in review["files"]:
            path = item["path"]
            need(path not in seen and not Path(path).is_absolute() and ".." not in Path(path).parts,
                 "Invalid or duplicate reviewed file path.")
            seen.add(path)
            if item["role"] == "criterion_ledger":
                need(path == "n1/milestones/ledger.json", "Unexpected criterion file.")
                raw = criterion_raw
            else:
                raw = ((donor_root if path.startswith(DONOR_PREFIX) else proof_root) / path).read_bytes()
            need(len(raw) == item["bytes"] and sha256(raw).hexdigest() == item["sha256"],
                 "Scientific acceptance does not bind these exact reviewed bytes: " + path)
    need(PREFIX + "independent_C11_C13_scope_receipt.json" in
         {x["path"] for x in review_12["files"]}, "Missing C12-to-C11 complete review hash chain.")
    for gate in GATES:
        row = next(m for m in before["milestones"] if m["id"] == gate)
        need(row["weight"] == 2 and not row.get("credit_parts"), "Original gate weight changed.")
        need(row["routes"][ROUTE]["status"] in {"open", "partial"}, "Gate already credited: " + gate)
        need(row.get("route_acceptance", {}).get(ROUTE, row["acceptance"]) == row["acceptance"],
             "Route acceptance differs from frozen literal acceptance.")
        if gate == "C12":
            verdict = review_12["verdict"]
            acceptance = review_12["literal_acceptance"]
            need(verdict["gate"] == gate and verdict["weight"] == 2, "Wrong C12 verdict.")
        else:
            verdict = review_11_13["verdicts"][gate]
            acceptance = review_11_13["literal_criteria"][gate]["acceptance"]
            need(review_11_13["literal_criteria"][gate]["weight"] == 2, "Review changed weight.")
        need(verdict["decision"] == "accept" and verdict["full_existing_gate"] is True,
             "No complete distinct scientific acceptance: " + gate)
        need(acceptance == row["acceptance"], "Review does not match original clauses: " + gate)

    after = deepcopy(before)
    need(merged not in before["main_evidence_commits"], "Duplicate research accounting pin.")
    after["main_evidence_commits"].append(merged)
    sources_by_id = {s["id"]: s for s in after["evidence"]}
    refs = {}
    for source in publication["sources"]:
        path = source["path"]
        main = source["availability"] == "assessed_main"
        need(source["availability"] in {"assessed_main", "open_pull_request"}, "Invalid availability.")
        need(main is not path.startswith(DONOR_PREFIX),
             "Every individual unmerged donor must retain its open-PR availability.")
        need(source["commit"] == (merged if main else DONOR_COMMIT), "Wrong proof commit pin.")
        need(source["pull_request"] == (321 if main else 268), "Wrong research PR provenance.")
        raw = ((proof_root if main else donor_root) / path).read_bytes()
        need(blob(raw) == source["blob_sha"], "Wrong proof blob: " + path)
        need(sha256(raw).hexdigest() == source["sha256"], "Wrong proof SHA-256: " + path)
        entry = {k: source[k] for k in ("path", "commit", "blob_sha", "availability", "pull_request", "kind")}
        entry["id"] = entry["commit"] + ":" + path
        entry["url"] = "https://github.com/" + before["repository"] + "/blob/" + entry["commit"] + "/" + path
        if entry["id"] in sources_by_id:
            need(sources_by_id[entry["id"]] == entry, "Existing evidence record would change.")
        else:
            after["evidence"].append(entry)
            sources_by_id[entry["id"]] = entry
        need(path not in refs, "Repeated publication source path.")
        refs[path] = entry["id"]

    donor_record = {"pull_request": 268, "commit": DONOR_COMMIT,
                    "state_at_assessment": "open", "branch": "work/dot-openai-november-to-n1-20261201"}
    if not any(x["pull_request"] == 268 and x["commit"] == DONOR_COMMIT for x in before["evidence_branches"]):
        after["evidence_branches"].append(donor_record)

    common = [PREFIX + "intrinsic_hard_fiber_geometry.md",
              PREFIX + "independent_intrinsic_geometry_review.md",
              PREFIX + "real_compact_input_stability.md",
              DONOR_PREFIX + "GUARDED_CHUNK_NETWORK_EXPANSION.md",
              DONOR_PREFIX + "EXACT_FIRST_COMPACT_REAL_COEFFICIENT_GAS.md",
              DONOR_PREFIX + "REAL_COARSE_JETS_OF_COMPACT_COEFFICIENT_GAS.md"]
    facts = {
        "C11": {
            "conclusion": "The actual compact factor-three overlap gauge integration preserves its full scalar, lifted Pfaffian, retained and original-source coefficients in a common connected norm with finite real jets. Intrinsic hard-fiber charts, nonlinear reconstruction and the true stationary center give volume- and step-label-independent bounds on an explicit incoming interaction domain containing the original bare input.",
            "paths": common + [PREFIX + "independent_C11_C13_scope_review.md", PREFIX + "independent_C11_C13_scope_receipt.json"],
            "hypotheses": [
                "Actual normalized hard gauge products, all 240 independent free links and 80 orbit Haar variables per cell; original smooth collar and positive-exponent adjoint Majorana source law.",
                "Arbitrary coarse holonomies with the declared sufficiently small intrinsic plaquette cap, bounded nonnegative mass, small positive coupling and the explicit complete-interaction primitive budget. Every supported fine component is integrated.",
                "Every desired finite real-jet order has its stated positive radius; later inherited quadratic/scalar data must meet the same explicit pre-integration hypotheses rather than being replaced by a new bare action."],
            "next": "Prove actual inherited outputs satisfy every stated next-input hypothesis together with critical physical source normalization (C14/C15).",
        },
        "C12": {
            "conclusion": "On the same actual compact incoming domain, fixed whitening and ordinary analytic event tags bound the complete scalar and all-source full-to-GOOD logarithm difference by C exp(-c delta^2/g^2). Finite incidence controls spatial entropy, the stated input schedule gives an explicit local scale sum, and the separate exact C10 history retains all compact GOOD/BAD/EXTERIOR labels and their full coefficient envelope.",
            "paths": common + [PREFIX + "rare_tags_with_fixed_whitening.md", PREFIX + "independent_C12_scope_review.md", PREFIX + "independent_C12_scope_receipt.json"],
            "hypotheses": [
                "One fixed whitening polynomial and ordinary internal partition, with physical GOOD radius R(g); no increasing-threshold residual quadratic error is discarded.",
                "All original rough, topological, saturated-source and orbit-Haar terms remain. Exterior coarse histories are explicitly retained with no asserted rare suppression.",
                "The local geometric accumulation is conditional on the stated admitted input schedule. The exact global density recursion uses the original C10 norms and its explicit extensive envelope; a local log bound is not substituted for a global next-input estimate."],
            "next": "Prove actual coarse-domain admission and physical running on common histories; retain the separately proved local complement price in the full C15-C18 induction.",
        },
        "C13": {
            "conclusion": "The entire actual compact overlap output has a fixed 68-channel relevant/marginal extraction with complete scalar prefactor, real finite-jet coefficient bounds and an exact bounded all-degree remainder. Exact full-spin/color and clover tests, actual AP lifts and the small-torus dependent-basis prescription retain every higher fermion and original-source coefficient.",
            "paths": common + [PREFIX + "full_real_output_extraction.md", PREFIX + "independent_C11_C13_scope_review.md", PREFIX + "independent_C11_C13_scope_receipt.json"],
            "hypotheses": [
                "The same complete compact incoming domain and original source normalization as C11; no hidden collar holomorphy or division by a physical retained Pfaffian.",
                "Actual asymmetric-forest symmetries, six full mass channels, forty derivative channels, twenty-one curvature pairs and the vacuum. The scalar mass and dimension-four orientation-odd term are retained.",
                "Full reference determinant/Haar/collar factors, mixed and coincident-source contacts, source-orbit integration and complete generated higher fermion degrees. Fixed real-jet cover estimates exclude only bulk degree-three Chern-Simons coefficients."],
            "next": "Use these actual running coefficients and full remainder in a proved mass prescription and output-to-next-input theorem; no critical trajectory is supplied by extraction alone.",
        },
    }
    exclusions = [
        "No credit for A09/E01 again, no native/Wilson dynamical transfer, and no criterion or weight revision.",
        "No interacting reflection positivity, B08 renormalized soft-mass identification, C14 physical massless normalization, C15 actual reentry, C16 physical running, C17 induction or C18 normalized-history closure.",
        "The original open-PR supplier availability remains explicit; a merged review does not relabel its unmerged inputs as assessed main.",
    ]
    for gate in GATES:
        row = next(m for m in after["milestones"] if m["id"] == gate)
        old = row["routes"][ROUTE]
        fact = facts[gate]
        evidence = []
        for path in fact["paths"]:
            need(path in refs, "Missing exact supplier publication binding: " + path)
            evidence.append({"source": refs[path], "sections": "Full proof and reviewed unchanged " + gate + " component scope",
                             "scope": fact["conclusion"] if sources_by_id[refs[path]]["kind"] == "proof_note" else "Distinct internal AI analytic acceptance and exact provenance for " + gate + "."})
        row["routes"][ROUTE] = {"status": "complete", "closure_note": fact["conclusion"],
                               "closure_evidence": evidence, "hypothesis_checks": fact["hypotheses"],
                               "excluded_claims": exclusions, "next_action": fact["next"]}
        for ref in old["closure_evidence"] + evidence:
            if ref not in row["evidence"]:
                row["evidence"].append(ref)

    after["assessment_updates"].append({
        "commit": merged, "previous_assessment": PREVIOUS_ASSESSMENT,
        "change_type": "reviewed_overlap_complete_real_C11_C12_C13",
        "summary": "Distinctly reviewed original C11/C12/C13 proofs add exactly 2+2+2 for adjoint overlap: complete real compact integration, all-source complement and full output extraction. Explicit open PR268 supplier provenance remains.",
        "route_point_deltas_rational": {r: manager.rational_record(6 if r == ROUTE else 0) for r in sorted(OLD_SCORES)},
        "accounting_only_point_deltas_rational": {r: manager.rational_record(0) for r in sorted(OLD_SCORES)},
        "completed_route_atoms": [ROUTE + ":" + g for g in GATES],
    })
    after["assessed_main"] = merged
    after["assessed_main_tree"] = publication["research_merge_tree"]
    after["route_assessment_scopes"][ROUTE].update(assessed_main=merged, latest_scope_review_commit=merged)
    after["review_scope"] += " Distinct internal AI reviews accept only the complete original overlap C11, C12 and C13 component gates on their explicit actual incoming domain; the unchanged C14-C18 physical induction obligations remain. Open PR268 analytic suppliers retain their availability."

    # Preservation assertions concern every field, not just displayed totals.
    for a, b in zip(before["milestones"], after["milestones"], strict=True):
        if a["id"] not in GATES:
            need(a == b, "Unreviewed milestone changed: " + a["id"])
        else:
            need(all(value == b[key] for key, value in a.items() if key not in {"routes", "evidence"}),
                 "Acceptance, dependencies or other original milestone metadata changed.")
            need(all(a["routes"][r] == b["routes"][r] for r in OLD_SCORES if r != ROUTE),
                 "Another route record changed.")
    permitted = {"milestones", "evidence", "evidence_branches", "main_evidence_commits", "assessed_main",
                 "assessed_main_tree", "assessment_updates", "route_assessment_scopes", "review_scope"}
    need(all(before[key] == after[key] for key in before.keys() - permitted), "Frozen rubric or unrelated metadata changed.")
    need(after["evidence"][:len(before["evidence"])] == before["evidence"], "Historical evidence changed.")
    need(after["assessment_updates"][:-1] == before["assessment_updates"], "Historical score updates changed.")
    need(after["evidence_branches"][:len(before["evidence_branches"])] == before["evidence_branches"], "Historical branch provenance changed.")
    errors = manager.validate(after)
    need(not errors, repr(errors))
    result = manager.assess(after)
    need(result["route_scores"] == OLD_SCORES | {ROUTE: Fraction(181, 5)}, "Incorrect exact route increment.")
    need(result["main_only_route_scores"] == OLD_MAIN, "Open suppliers silently upgraded to main-only evidence.")
    for key in ("headline_score", "main_only_headline_score", "cross_route_coverage", "main_only_cross_route_coverage"):
        need(result[key] == baseline[key], "Unexpected cross-route or headline change: " + key)
    need(result["milestone_count"] == 75 and result["atomic_gate_count"] == 86 and result["total_points"] == 100,
         "Rubric dimensions changed.")
    return after


def main():
    parser = ArgumentParser(description=__doc__)
    for option in ("baseline", "criterion-ledger", "publication", "proof-root", "donor-root", "output-dir"):
        parser.add_argument("--" + option, required=True, type=Path)
    args = parser.parse_args()
    need(not args.output_dir.exists() or not any(args.output_dir.iterdir()), "Use a clean output directory.")
    after = build(args.baseline.read_bytes(), json.loads(args.publication.read_text()), args.proof_root,
                  args.donor_root, args.criterion_ledger.read_bytes())
    args.output_dir.mkdir(parents=True, exist_ok=True)
    for name, text in {"ledger.json": manager.exact_json(after) + "\n", **manager.products(after)}.items():
        (args.output_dir / name).write_text(text)
    print(manager.exact_json(manager.assess(after)["route_scores"]))


if __name__ == "__main__":
    main()
