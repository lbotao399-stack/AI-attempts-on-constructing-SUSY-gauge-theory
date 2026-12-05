#!/usr/bin/env python3
"""Exactly A09 and E01, unchanged map, exact already-merged public records."""
from argparse import ArgumentParser
from copy import deepcopy
from fractions import Fraction
from hashlib import sha1
from pathlib import Path
import json
import importlib.util

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("manager", HERE / "manage.py")
manager = importlib.util.module_from_spec(spec)
spec.loader.exec_module(manager)
MAIN = "16b339afb085c1c1a8dfa6ca6f02ec49f55d221f"
TREE = "ff0241a10db2778badd917f66cb32dfbe8b0d970"
BASELINE = "00146e898eef008eeaa0c99a22bff5063f11e864"
PREVIOUS_SCORE = "6035fea1e48b7fbf4cd5d66beff61fda9101ecba"
ROUTE = "adjoint_overlap"
PREFIX = "n1/research/overlap_adjoint_20261205/"
GATES = ("A09", "E01")
PINS = {
    "nonabelian_center_index.md": ("2d17682fdcb527df320e3797973cdd1b4a13802c", "proof_note"),
    "nonabelian_index_review.md": ("fe47ae84324e2ab8951d1770299a60c91b3072ef", "scope_review"),
    "onsite_axial_sources.md": ("39d638ac8608e7137b3beb9999f097246f63d3ce", "proof_note"),
    "e01_symmetry_audit.md": ("a0ca962a332b4d341d1352ea2f06fbb30d8a1c9a", "proof_note"),
    "e01_rectangular_review.md": ("f70fc988f88c505bf54d0a10c7bdeeddb5798dbf", "scope_review"),
}
EXPECTED = {"native_original": 25, "native_corners": 26, "wilson_majorana": Fraction(1012,25), ROUTE: 28}
EXPECTED_MAIN = {"native_original": 20, "native_corners": 21, "wilson_majorana": 0, ROUTE: 20}
UPDATE = "reviewed_overlap_A09_E01_full_collar_center_and_rectangular_channels"

def need(test, message):
    if not test:
        raise ValueError(message)

def blob(raw):
    return sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()

def build(base_raw, proof_dir):
    need(blob(base_raw) == BASELINE, "Unexpected or already scored baseline bytes.")
    before = json.loads(base_raw, parse_float=Fraction)
    need(before["map_version"] == "1.6.0" and not manager.validate(before), "Wrong rubric baseline.")
    baser = manager.assess(before)
    need(baser["route_scores"] == EXPECTED and baser["main_only_route_scores"] == EXPECTED_MAIN, "Wrong baseline scores.")
    after = deepcopy(before)
    need(MAIN not in before["main_evidence_commits"], "Duplicate assessed-main evidence pin.")
    after["main_evidence_commits"].append(MAIN)
    refs = {}
    for name, (pin, kind) in PINS.items():
        need(blob((proof_dir / name).read_bytes()) == pin, "Wrong merged evidence bytes: " + name)
        path = PREFIX + name
        ident = MAIN + ":" + path
        need(ident not in {v["id"] for v in before["evidence"]}, "Duplicate evidence: " + name)
        after["evidence"].append({"id":ident,"path":path,"commit":MAIN,"blob_sha":pin,
                                  "availability":"assessed_main","pull_request":316,"kind":kind,
                                  "url":"https://github.com/"+before["repository"]+"/blob/"+MAIN+"/"+path})
        refs[name] = ident
    facts = {
        "A09": (
            "On every component of the actual closed center-twisted overlap collar, the true donor index obeys the mod-four center flux law. Exact cochain changes, Ward/mass terms, zero-mode saturation and the undivided quarter-turn sign are retained.",
            ("nonabelian_center_index.md","onsite_axial_sources.md","nonabelian_index_review.md"),
            ["Actual adjoint gap and represented plaquette cap 1/60, exact trisection and smooth real bundle comparison, periodic rectangular gauge data and the original AP line.",
             "Exact full overlap kernel in one adjoint Majorana orientation; all source coefficients and zero-vacuum sectors. The mass sign law is an undivided polynomial identity."],
            ["No native/Wilson credit transfer, renormalized mass or interacting continuum Ward closure."],
            "Retain the established source-level axial selection and center-background response in the renormalized physical Ward tests."),
        "E01": (
            "The actual thermal rectangular overlap symmetries give the complete spinor mixing basis through dimension 9/2, including mass-spurion channels and cubic Fierz terms; separate divergences, Bianchi identities, target-equation relations and potential anomaly representatives are recorded.",
            ("e01_symmetry_audit.md","onsite_axial_sources.md","e01_rectangular_review.md"),
            ["Zero-background thermal rectangular torus, equal-spatial-period permutations only, four reflections, actual AP time and odd physical sources; general center backgrounds act by pullback.",
             "Exact overlap axial law and invertible raw source contact; local target-jet quotients with the stated continuum equations, distinct from finite-cutoff contact identities."],
            ["No claim of values of mixing coefficients, an interacting insertion expansion, renormalized Ward restoration or continuum supersymmetry."],
            "Use the established actual-regulator basis and source parity in the interacting renormalized current/contact estimates.")
    }
    for gate in GATES:
        row = next(m for m in after["milestones"] if m["id"] == gate)
        old = row["routes"][ROUTE]
        need(row["weight"] == 1 and old["status"] in {"open","partial"}, "Ineligible or duplicate gate: "+gate)
        need(row.get("route_acceptance", {}).get(ROUTE, row["acceptance"]) == row["acceptance"], "Criteria changed.")
        conclusion, names, hypotheses, exclusions, next_step = facts[gate]
        evidence = [{"source":refs[name], "sections":"Full proved and reviewed scope for "+gate,
                     "scope":conclusion if PINS[name][1] == "proof_note" else "Distinct internal scope review of unchanged "+gate+"."} for name in names]
        row["routes"][ROUTE] = {"status":"complete","closure_note":conclusion,"closure_evidence":evidence,
                              "hypothesis_checks":hypotheses,"excluded_claims":exclusions,"next_action":next_step}
        for ref in old.get("closure_evidence", [])+evidence:
            if ref not in row["evidence"]:
                row["evidence"].append(ref)
    after["assessment_updates"].append({
        "commit":MAIN,"previous_assessment":PREVIOUS_SCORE,"change_type":UPDATE,
        "summary":"Merged PR #316 closes unchanged A09 and E01 for adjoint overlap alone: all-collar center law and actual rectangular spinor mixing.",
        "route_point_deltas_rational":{r:manager.rational_record(2 if r==ROUTE else 0) for r in sorted(EXPECTED)},
        "accounting_only_point_deltas_rational":{r:manager.rational_record(0) for r in sorted(EXPECTED)},
        "completed_route_atoms":[ROUTE+":"+g for g in GATES],
    })
    after["assessed_main"],after["assessed_main_tree"]=MAIN,TREE
    after["route_assessment_scopes"][ROUTE].update(assessed_main=MAIN,latest_scope_review_commit=MAIN)
    after["review_scope"] += " The independently reviewed PR #316 proofs close A09 and E01 on the actual adjoint overlap route, with unchanged acceptance and weights."
    for a,b in zip(before["milestones"],after["milestones"],strict=True):
        if a["id"] not in GATES:
            need(a==b,"Unreviewed milestone changed.")
        else:
            need(all(v==b[k] for k,v in a.items() if k not in {"evidence","routes"}), "Acceptance or dependencies changed.")
            need(all(a["routes"][r]==b["routes"][r] for r in EXPECTED if r!=ROUTE),"Prior route changed.")
    permitted={"milestones","evidence","main_evidence_commits","assessed_main","assessed_main_tree","assessment_updates","route_assessment_scopes","review_scope"}
    need(all(before[k]==after[k] for k in before.keys()-permitted), "Original rubric metadata changed.")
    need(after["evidence"][:len(before["evidence"])]==before["evidence"] and after["assessment_updates"][:-1]==before["assessment_updates"],"Previous evidence or history changed.")
    errors=manager.validate(after)
    need(not errors,repr(errors))
    out=manager.assess(after)
    need(out["route_scores"]==EXPECTED|{ROUTE:30} and out["main_only_route_scores"]==EXPECTED_MAIN|{ROUTE:22}, "Incorrect route scores.")
    need(out["headline_score"]==baser["headline_score"] and out["cross_route_coverage"]==baser["cross_route_coverage"] and out["main_only_cross_route_coverage"]==baser["main_only_cross_route_coverage"],"Headline or cross-route coverage changed.")
    return after

def main():
    p=ArgumentParser(description=__doc__)
    for option in ("baseline","proof-dir","output-dir"):
        p.add_argument("--"+option,required=True,type=Path)
    a=p.parse_args()
    need(not a.output_dir.exists() or not any(a.output_dir.iterdir()),"Use a clean output directory.")
    ledger=build(a.baseline.read_bytes(),a.proof_dir)
    a.output_dir.mkdir(parents=True,exist_ok=True)
    for name,data in {"ledger.json":manager.exact_json(ledger)+"\n",**manager.products(ledger)}.items():
        (a.output_dir/name).write_text(data)
    print(manager.exact_json(manager.assess(ledger)["route_scores"]))
if __name__=="__main__":
    main()
