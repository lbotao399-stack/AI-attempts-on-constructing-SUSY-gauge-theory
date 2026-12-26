"""Independent exact recount and hostile substitutions for the six overlap grade decisions.

The candidate does not publish until a distinct implementation review is bound
to its exact bytes.  The previous map is an immutable reviewed archive.
"""
from copy import deepcopy
from fractions import Fraction
import json
import runpy
from pathlib import Path
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BEFORE = HERE / "history/map_1_12_0"
helpers = runpy.run_path(str(HERE / "test_ordered_ward.py"))
read, manager, coord = (helpers[k] for k in ("read", "manager", "coord"))
ROUTE = "adjoint_overlap"
F = Fraction
TARGET = {"D04.2":F(4,5), "D07.2":F(4,5), "D10.2":F(8,5), "E09":F(1), "E11":F(1), "F01":F(1)}
REFUSED = {"D03.2.2", "D09", "D12"}
DEFAULT = {"complete":F(1), "partial":F(1,2), "open":F(0), "blocked":F(0)}
BEFORE_TOTALS = {"native_original":F("39.8"), "native_corners":F("37.8"), "wilson_majorana":F("72.7"), ROUTE:F("79.7")}
AFTER_TOTALS = {**BEFORE_TOTALS, ROUTE:F("81.25")}
COMPLETED = {"native_original":F(25), "native_corners":F(26), "wilson_majorana":F("45.68"), ROUTE:F("59.4")}
ARCHIVE = {
    "README.md": "b88815b494700e4a176033ded821dc47d446852a",
    "assessment.json": "e7e0b1e3f188b5c5e3974c470a75c2c2e62566a5",
    "catalog.md": "ab5ea6f6c2ba71d0b051288cb1b9d9f09b4eaf76",
    "ledger.json": "d0211bca7fc5ae5ad32ab665b30d654d1ef4fca1",
    "obstructions.md": "4e008553e54a4c08b4bd954c8d611ed60b26c4ab",
    "project.json": "e83a75a60854c588eeda91c6d50073b834923ee1",
    "revisions.md": "21787f70124db5b1acd94a5e85bb19163abbac7e",
    "scope_audit.md": "60abec1e5d9c2cded2b44fb6f3363892da8b632f",
    "workflow.md": "2a5297782c2dd7e4f6e10f8c86378d41e49f15dc",
    "programs/coordination/manage.py": "bca93d831287504b07772d726c8fee1229037381",
    "programs/n1/milestones/manage.py": "774a1280ce14ae405a22aaa0e8b43c4e37902038",
    "programs/n1/milestones/published_pin.py": "cf0ad2edb03450f5b0f0a7ff5c170e5cdf2cd065",
    "programs/n1/milestones/test_overlap_spin.py": "89f144f8d960844e7fdd6b92cbda98908fc24cac",
}

def atoms(data):
    out = {}
    def walk(node, weight):
        if "credit_parts" not in node:
            assert node["id"] not in out
            out[node["id"]] = node, weight
        else:
            weights = [F(c["credit_units"],node["credit_divisor"]) for c in node["credit_parts"]]
            assert sum(weights) == weight
            for child, w in zip(node["credit_parts"],weights):
                walk(child,w)
    for node in data["milestones"]:
        walk(node,F(node["weight"]))
    return out

def state(data, atom, route=ROUTE):
    return atoms(data)[atom][0]["routes"][route]

def tally(data):
    graded = {r["id"]:F(0) for r in data["routes"]}
    completed = dict(graded)
    for node, weight in atoms(data).values():
        for route,s in node["routes"].items():
            grade = F(s.get("grade",DEFAULT[s["status"]]))
            graded[route] += weight*grade
            completed[route] += weight*(s["status"]=="complete")
    return graded, completed

class PartialGrade(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.old = read(BEFORE/"ledger.json")
        cls.before = read(BEFORE/"assessment.json")
        cls.plan = manager.grade_plan()
        cls.candidate = runpy.run_path(str(HERE/"partial_grade_published_pin.py"))["GRADE_CODE_REVIEW"] is None
        cls.ledger = manager.overlap_grade_ledger(candidate=cls.candidate)
        cls.after = json.loads(manager.exact_json(manager.assess(cls.ledger)),parse_float=F)

    def check(self, ledger):
        return manager.validate(ledger,candidate=self.candidate)

    def test_frozen_spin_review_and_archived_programs(self):
        for name, expected in ARCHIVE.items():
            with self.subTest(path=name):
                self.assertEqual(manager.git_blob((BEFORE/name).read_bytes()),expected)
        self.assertEqual(self.old,manager.overlap_spin_ledger())
        self.assertEqual(manager.validate(self.old),[])
        for path, output in manager.products(self.old).items():
            self.assertEqual(output.encode(),(BEFORE/path).read_bytes(),path)

    def test_exact_replay_and_no_input_mutation(self):
        self.assertEqual(self.check(self.ledger),[])
        self.assertEqual(self.ledger,manager.overlap_grade_ledger(candidate=self.candidate))
        self.assertEqual(self.old,read(BEFORE/"ledger.json"))
        self.assertEqual((manager.exact_json(self.ledger)+"\n").encode(),(HERE/"ledger.json").read_bytes())
        for path,output in manager.products(self.ledger).items():
            self.assertEqual(output.encode(),(HERE/path).read_bytes(),path)

    def test_absolute_budgets_grades_and_totals(self):
        old,new=atoms(self.old),atoms(self.ledger)
        self.assertEqual(len(old),103)
        self.assertEqual(len(new),103)
        self.assertEqual(sum(w for _,w in new.values()),100)
        self.assertEqual({k:v[1] for k,v in old.items()},{k:v[1] for k,v in new.items()})
        self.assertEqual(tally(self.old),(BEFORE_TOTALS,COMPLETED))
        self.assertEqual(tally(self.ledger),(AFTER_TOTALS,COMPLETED))
        self.assertEqual(sum(TARGET.values())/4,F(31,20))
        self.assertEqual({a for a in new if "grade" in state(self.ledger,a)},set(TARGET))
        for atom,w in TARGET.items():
            self.assertEqual(old[atom][1],w)
            self.assertEqual(state(self.old,atom)["status"],"partial")
            self.assertEqual(F(state(self.ledger,atom)["grade"]),F(3,4))
        for atom in REFUSED:
            self.assertEqual(state(self.old,atom),state(self.ledger,atom))
        for atom in old:
            for route in old[atom][0]["routes"]:
                p,s=state(self.old,atom,route),state(self.ledger,atom,route)
                self.assertEqual(p["status"],s["status"],(atom,route))
                if route!=ROUTE or atom not in TARGET:
                    self.assertEqual(p,s,(atom,route))
                else:
                    self.assertEqual({k:p[k] for k in p if k!="closure_evidence"},
                                     {k:s[k] for k in p if k!="closure_evidence"},atom)
        self.assertEqual(self.after["route_scores"],AFTER_TOTALS)
        self.assertEqual(self.after["explicit_grade_count"],6)
        self.assertEqual(self.after["main_only_route_scores"][ROUTE],F("81.25"))
        self.assertEqual(self.after["atomic_status_counts"],self.before["atomic_status_counts"])
        for route,c in self.after["route_credit_breakdown"].items():
            self.assertEqual(c["completed_weight"],COMPLETED[route])

    def test_reject_science_score_and_evidence_substitutions(self):
        mutations = {
            "grade":lambda x:state(x,"D04.2").update(grade=1),
            "completion":lambda x:state(x,"D04.2").update(status="complete"),
            "refused":lambda x:state(x,"D03.2.2").update(grade=F(3,4)),
            "route":lambda x:state(x,"F01","wilson_majorana").update(grade=F(3,4)),
            "weight":lambda x:atoms(x)["D07.2"][0].update(credit_units=5),
            "basis":lambda x:state(x,"F01").pop("grade_basis"),
            "review":lambda x:state(x,"F01").pop("grade_review"),
            "empty review":lambda x:state(x,"F01")["grade_review"].update(evidence=[]),
            "same-family":lambda x:state(x,"F01")["grade_review"].update(reviewer_family=state(x,"F01")["grade_review"]["author_family"]),
            "proof":lambda x:state(x,"F01").update(closure_evidence=[]),
            "closure rewrite":lambda x:state(x,"E11").update(closure_note="changed previous scope"),
            "old evidence":lambda x:x["evidence"][0].update(blob_sha="0"*40),
            "duplicate source":lambda x:x["evidence"].append(deepcopy(x["evidence"][-1])),
            "pin":lambda x:next(s for s in x["evidence"] if s["path"].endswith("overlap_f01_grade_scope_dec25.md")).update(blob_sha="0"*40),
            "old revision":lambda x:x["scoring_revision_history"].pop(),
            "repeat decision":lambda x:x["scoring_revision"]["proof_decisions"].append(deepcopy(x["scoring_revision"]["proof_decisions"][0])),
        }
        for name,mutate in mutations.items():
            bad=deepcopy(self.ledger)
            mutate(bad)
            with self.subTest(name=name):
                self.assertTrue(self.check(bad),"accepted tampering: "+name)

    def test_coordination_independently_recounts_and_rejects_tampering(self):
        routes=set(AFTER_TOTALS)
        coord.validate_overlap_grade_assessment(self.after,routes,candidate=self.candidate)
        if self.candidate:
            with self.assertRaises(coord.Invalid):
                coord.validate_overlap_grade_assessment(self.after,routes)
        mutations={
            "grade score":lambda x:x["route_scores"].update(adjoint_overlap=F("81.75")),
            "main-only":lambda x:x["main_only_route_scores"].update(adjoint_overlap=F("81.75")),
            "completed":lambda x:x["route_credit_breakdown"][ROUTE].update(completed_weight=F("60.4")),
            "atomic count":lambda x:x["atomic_status_counts"][ROUTE].update(complete=999),
            "category":lambda x:x["categories"][0]["scores"].update(adjoint_overlap=0),
            "other route":lambda x:x["route_scores"].update(wilson_majorana=F("73.7")),
            "explicit count":lambda x:x.update(explicit_grade_count=7),
            "parent credit":lambda x:x["refined_milestones"]["D04"]["route_credit"].update(adjoint_overlap=F(1)),
        }
        for name,mutate in mutations.items():
            bad=deepcopy(self.after)
            mutate(bad)
            with self.subTest(name=name),self.assertRaises(coord.Invalid):
                coord.validate_overlap_grade_assessment(bad,routes,candidate=self.candidate)

    def test_receipt_is_required_for_publication(self):
        candidate = manager.overlap_grade_ledger(candidate=True,receipt=False)
        self.assertEqual(manager.validate(candidate,candidate=True),[])
        self.assertTrue(manager.validate(candidate))
        if self.candidate:
            self.assertTrue(manager.grade_reviewed_programs())
            self.assertEqual(self.after["assessment_state"],"proposed")
            fake=deepcopy(candidate)
            fake["scoring_revision"]["review_status"]="reviewed"
            self.assertTrue(manager.validate(fake))
            with self.assertRaises(ValueError):
                manager.overlap_grade_ledger()
        else:
            self.assertEqual(manager.grade_reviewed_programs(),[])
            self.assertEqual(manager.validate(self.ledger),[])
            self.assertEqual(self.after["assessment_state"],"reviewed")

if __name__=="__main__":
    unittest.main(verbosity=2)
