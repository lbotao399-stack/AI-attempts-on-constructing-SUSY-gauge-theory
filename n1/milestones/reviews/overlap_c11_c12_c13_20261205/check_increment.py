#!/usr/bin/env python3
"""Independent exact accounting/provenance audit; no scientific proof verdict.

The reviewer is GPT-6 Astra Pro /root/current_basis, distinct from the builder
author /root. All mutations below are in-memory synthetic rejection controls.
The caller supplies the actually published input manifest and exact files.
"""

from argparse import ArgumentParser
from copy import deepcopy
from fractions import Fraction
from hashlib import sha1, sha256
from pathlib import Path
import importlib.util
import json
import re


ROOT = Path(__file__).resolve().parents[4]
GATES = ("C11", "C12", "C13")
ROUTE = "adjoint_overlap"
UV = "n1/research/overlap_adjoint_20261205/continuation40/uv/"
DONOR = "n1/research/openai_november_reproduction_20261201/overlap/"
BASELINE_BLOB = "3bae03f50b7c396e677c6d32aaa4887ad47d7a6f"
CRITERION_BLOB = "0e11a9da2ace218beba985fdaf6dca46a75d5057"
CHECKS = []
REJECTIONS = []


def check(name, condition):
    if not condition:
        raise AssertionError(name)
    CHECKS.append(name)


def load(raw):
    return json.loads(raw, parse_float=Fraction)


def blob(raw):
    return sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    result = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(result)
    return result


def leaves(node, weight):
    if "credit_parts" not in node:
        return [(node, weight)]
    result = []
    child_sum = Fraction(0)
    for child in node["credit_parts"]:
        child_weight = Fraction(child["credit_units"], node["credit_divisor"])
        child_sum += child_weight
        result.extend(leaves(child, child_weight))
    check("child_weights_sum_" + node["id"], child_sum == weight)
    return result


def own_scores(ledger):
    entries = []
    for row in ledger["milestones"]:
        entries.extend(leaves(row, Fraction(row["weight"])))
    check("unique_atomic_ids", len({row["id"] for row, _ in entries}) == len(entries))
    check("eighty_six_atoms", len(entries) == 86)
    check("one_hundred_total_weight", sum((w for _, w in entries), Fraction(0)) == 100)
    sources = {s["id"]: s for s in ledger["evidence"]}
    totals, main = {}, {}
    for route in (r["id"] for r in ledger["routes"]):
        complete = [(row, w) for row, w in entries if row["routes"][route]["status"] == "complete"]
        totals[route] = sum((w for _, w in complete), Fraction(0))
        main[route] = sum((w for row, w in complete if all(
            sources[e["source"]]["availability"] == "assessed_main"
            for e in row["routes"][route]["closure_evidence"])), Fraction(0))
    return entries, totals, main


class Overlay:
    """Read-only in-memory file overrides for synthetic builder controls."""

    def __init__(self, root, changes=None, relative=""):
        self.root = root
        self.changes = changes or {}
        self.relative = relative

    def __truediv__(self, path):
        return Overlay(self.root, self.changes, str(Path(self.relative) / path))

    def read_bytes(self):
        if self.relative in self.changes:
            return self.changes[self.relative]
        return (self.root / self.relative).read_bytes()

    def read_text(self):
        return self.read_bytes().decode()


def main():
    parser = ArgumentParser(description=__doc__)
    for flag in ("baseline", "criterion-ledger", "candidate-dir", "publication",
                 "proof-root", "donor-root", "output"):
        parser.add_argument("--" + flag, required=True, type=Path)
    args = parser.parse_args()
    manager = module("independent_uv_manager", ROOT / "n1/milestones/manage.py")
    builder = module("independent_uv_builder", ROOT / "n1/milestones/apply_overlap_c11_c12_c13_update.py")
    base_raw = args.baseline.read_bytes()
    criterion_raw = args.criterion_ledger.read_bytes()
    candidate_raw = (args.candidate_dir / "ledger.json").read_bytes()
    before, after = load(base_raw), load(candidate_raw)
    publication = load(args.publication.read_bytes())
    merged = publication["research_merge_commit"]
    check("exact_published_baseline_blob", blob(base_raw) == BASELINE_BLOB)
    check("separate_frozen_criterion_blob", blob(criterion_raw) == CRITERION_BLOB)
    check("actual_merged_research_manifest", publication["research_pull_request"] == 321
          and publication["research_merged"] is True
          and re.fullmatch("[0-9a-f]{40}", merged) is not None)
    check("literal_map_version_unchanged", before["map_version"] == after["map_version"] == "1.6.0")
    check("seventy_five_milestones", len(before["milestones"]) == len(after["milestones"]) == 75)

    old_atoms, old_scores, old_main = own_scores(before)
    new_atoms, new_scores, new_main = own_scores(after)
    check("own_exact_baseline_151_over_5", old_scores[ROUTE] == Fraction(151, 5))
    check("own_exact_candidate_181_over_5", new_scores[ROUTE] == Fraction(181, 5))
    check("own_unchanged_main_only_111_over_5", old_main == new_main
          and new_main[ROUTE] == Fraction(111, 5))
    check("other_route_scores_preserved", all(new_scores[r] == s for r, s in old_scores.items() if r != ROUTE))
    check("new_mathematics_exactly_six", new_scores[ROUTE] - old_scores[ROUTE] == 6)
    check("coherent_headline_not_pooled", max(new_scores.values()) == Fraction(1012, 25))

    restored = deepcopy(after)
    changed = []
    for old, new, out in zip(before["milestones"], after["milestones"], restored["milestones"], strict=True):
        check("same_milestone_order_" + old["id"], old["id"] == new["id"])
        if old == new:
            continue
        changed.append(old["id"])
        check("only_accepted_gate_changed_" + old["id"], old["id"] in GATES)
        check("only_overlap_record_changed_" + old["id"], all(
            old["routes"][r] == new["routes"][r] for r in old["routes"] if r != ROUTE))
        check("gate_evidence_is_append_only_" + old["id"],
              new["evidence"][:len(old["evidence"])] == old["evidence"])
        check("new_complete_entire_original_gate_" + old["id"],
              old["routes"][ROUTE]["status"] in {"open", "partial"}
              and new["routes"][ROUTE]["status"] == "complete"
              and old["weight"] == new["weight"] == 2)
        out["routes"][ROUTE] = deepcopy(old["routes"][ROUTE])
        out["evidence"] = deepcopy(old["evidence"])
        check("all_original_gate_metadata_preserved_" + old["id"], out == old)
    check("exact_three_gate_set", changed == list(GATES))
    for key in ("evidence", "evidence_branches", "main_evidence_commits", "assessment_updates"):
        check("old_complete_prefix_" + key, after[key][:len(before[key])] == before[key])
    check("one_new_research_accounting_record", len(after["assessment_updates"]) == len(before["assessment_updates"]) + 1)
    update = after["assessment_updates"][-1]
    check("exact_three_atomic_awards", update["completed_route_atoms"] == [ROUTE + ":" + g for g in GATES])
    check("published_update_pins", update["commit"] == merged
          and update["previous_assessment"] == publication["baseline_assessment_commit"])
    for route in old_scores:
        value = update["route_point_deltas_rational"][route]
        check("exact_delta_" + route, Fraction(value["numerator"], value["denominator"]) == (6 if route == ROUTE else 0))
        value = update["accounting_only_point_deltas_rational"][route]
        check("zero_accounting_award_" + route, Fraction(value["numerator"], value["denominator"]) == 0)
    check("review_history_appended", after["review_scope"].startswith(before["review_scope"]))
    for route in old_scores:
        if route != ROUTE:
            check("other_assessment_scope_preserved_" + route,
                  after["route_assessment_scopes"][route] == before["route_assessment_scopes"][route])
    local_scope = deepcopy(after["route_assessment_scopes"][ROUTE])
    for key in ("assessed_main", "latest_scope_review_commit"):
        check("new_scope_publication_" + key, local_scope[key] == merged)
        if key in before["route_assessment_scopes"][ROUTE]:
            local_scope[key] = before["route_assessment_scopes"][ROUTE][key]
        else:
            del local_scope[key]
    check("earlier_overlap_scope_metadata_preserved", local_scope == before["route_assessment_scopes"][ROUTE])
    allowed = {"evidence", "evidence_branches", "main_evidence_commits", "assessment_updates",
               "review_scope", "assessed_main", "assessed_main_tree", "route_assessment_scopes"}
    for key in allowed:
        restored[key] = deepcopy(before[key])
    check("entire_prior_payload_restored", restored == before)

    sources = {s["id"]: s for s in after["evidence"]}
    for source in publication["sources"]:
        path = source["path"]
        donor = path.startswith(DONOR)
        check("immutable_supplier_availability_" + path, not donor or (
            source["availability"] == "open_pull_request" and source["pull_request"] == 268
            and source["commit"] == "1d383577891aae0fb515c86c5817da9657528b94"))
        raw = ((args.donor_root if donor else args.proof_root) / path).read_bytes()
        check("actual_publication_bytes_" + path,
              blob(raw) == source["blob_sha"] and sha256(raw).hexdigest() == source["sha256"])
        key = source["commit"] + ":" + path
        check("publication_registered_" + path, key in sources and all(
            sources[key][field] == source[field]
            for field in ("path", "commit", "blob_sha", "availability", "pull_request", "kind")))
    for gate in GATES:
        row = next(m for m in after["milestones"] if m["id"] == gate)
        retained = [sources[e["source"]] for e in row["routes"][ROUTE]["closure_evidence"]]
        check("all_three_open_gas_suppliers_" + gate, {
            DONOR + "GUARDED_CHUNK_NETWORK_EXPANSION.md",
            DONOR + "EXACT_FIRST_COMPACT_REAL_COEFFICIENT_GAS.md",
            DONOR + "REAL_COARSE_JETS_OF_COMPACT_COEFFICIENT_GAS.md"}.issubset({
                s["path"] for s in retained if s["availability"] == "open_pull_request"}))

    for name in ("independent_C11_C13_scope_receipt.json", "independent_C12_scope_receipt.json"):
        receipt = load((args.proof_root / UV / name).read_bytes())
        check("distinct_scientific_review_" + name,
              receipt["reviewer"] == "ChatGPT GPT-6 Astra Pro /root/current_basis"
              and receipt["route"] == ROUTE)
        for record in receipt["files"]:
            path = record["path"]
            raw = criterion_raw if record["role"] == "criterion_ledger" else (
                (args.donor_root if path.startswith(DONOR) else args.proof_root) / path).read_bytes()
            check("full_scientific_hash_chain_" + name + ":" + path,
                  len(raw) == record["bytes"] and sha256(raw).hexdigest() == record["sha256"])
    check("baseline_manager_valid", manager.validate(before) == [])
    check("candidate_manager_valid", manager.validate(after) == [])
    assessed = manager.assess(after)
    check("manager_agrees_with_independent_exact_arithmetic",
          assessed["route_scores"] == new_scores and assessed["main_only_route_scores"] == new_main)
    for name, content in manager.products(after).items():
        check("generated_product_exact_" + name, (args.candidate_dir / name).read_bytes() == content.encode())
    rebuilt = builder.build(base_raw, publication, args.proof_root, args.donor_root, criterion_raw)
    check("builder_reproduces_actual_candidate", rebuilt == after)

    def rejects(label, *, base=base_raw, pub=publication, proof=args.proof_root, criterion=criterion_raw):
        try:
            builder.build(base, pub, proof, args.donor_root, criterion)
        except (ValueError, AssertionError) as exc:
            REJECTIONS.append({"case": label, "reason": str(exc)})
            return
        raise AssertionError("Accepted invalid synthetic mutation: " + label)

    rejects("duplicate full proof award", base=candidate_raw)
    rejects("changed frozen scientific criterion bytes", criterion=criterion_raw + b"\n")
    bad = deepcopy(publication)
    bad["research_merged"] = False
    rejects("unmerged research", pub=bad)
    bad = deepcopy(publication)
    bad["research_merge_commit"] = "z" * 40
    rejects("nonhex research commit", pub=bad)
    bad = deepcopy(publication)
    bad["sources"] = [s for s in bad["sources"] if s["path"] != DONOR + "GUARDED_CHUNK_NETWORK_EXPANSION.md"]
    rejects("missing essential analytic supplier", pub=bad)
    proof_path = UV + "real_compact_input_stability.md"
    changed_proof = (args.proof_root / proof_path).read_bytes() + b"\nChanged after scientific review.\n"
    bad = deepcopy(publication)
    for source in bad["sources"]:
        if source["path"] == proof_path:
            source["sha256"] = sha256(changed_proof).hexdigest()
            source["blob_sha"] = blob(changed_proof)
    rejects("republished changed proof with stale accepted receipt", pub=bad,
            proof=Overlay(args.proof_root, {proof_path: changed_proof}))
    for field, value, label in (("route", "wilson_majorana", "wrong scientific review route"),
                                ("author_reviewed", "ChatGPT GPT-6 Astra Pro /root/current_basis", "self-review")):
        path = UV + "independent_C12_scope_receipt.json"
        receipt = load((args.proof_root / path).read_bytes())
        receipt[field] = value
        rejects(label, proof=Overlay(args.proof_root, {path: (json.dumps(receipt, indent=2) + "\n").encode()}))
    bad = deepcopy(publication)
    source = next(s for s in bad["sources"] if s["path"] == DONOR + "GUARDED_CHUNK_NETWORK_EXPANSION.md")
    source.update(availability="assessed_main", commit=merged, pull_request=321)
    rejects("one unmerged supplier silently relabeled main", pub=bad,
            proof=Overlay(args.proof_root, {source["path"]: (args.donor_root / source["path"]).read_bytes()}))

    def exact(values):
        return {k: {"numerator": v.numerator, "denominator": v.denominator} for k, v in values.items()}

    result = {
        "reviewer": "ChatGPT GPT-6 Astra Pro /root/current_basis",
        "implementation_author": "ChatGPT GPT-6 Astra Pro /root", "human_operator": "Li Botao",
        "scope": "Exact bookkeeping and source provenance only; mathematical acceptance is separately recorded.",
        "assertion_count": len(CHECKS), "checks": CHECKS, "rejected_mutations": REJECTIONS,
        "baseline_route_scores_rational": exact(old_scores), "candidate_route_scores_rational": exact(new_scores),
        "main_only_route_scores_rational": exact(new_main),
        "atomic_count": len(new_atoms), "milestone_count": len(after["milestones"]),
        "new_atomic_awards": [ROUTE + ":" + g for g in GATES],
        "files": [{"path": str(p), "sha256": sha256(p.read_bytes()).hexdigest(), "git_blob": blob(p.read_bytes())}
                  for p in (args.baseline, args.criterion_ledger, args.publication,
                            args.candidate_dir / "ledger.json", args.candidate_dir / "assessment.json",
                            ROOT / "n1/milestones/apply_overlap_c11_c12_c13_update.py", Path(__file__))],
    }
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"assertions": len(CHECKS), "rejected_mutations": len(REJECTIONS),
                      "overlap_score": str(new_scores[ROUTE]), "main_only": str(new_main[ROUTE]),
                      "output": str(args.output)}))


if __name__ == "__main__":
    main()
