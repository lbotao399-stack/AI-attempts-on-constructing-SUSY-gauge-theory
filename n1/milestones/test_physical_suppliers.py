"""Audit the map 1.8 increment. Synthetic failures exist only in memory."""
from __future__ import annotations

import copy
from fractions import Fraction
import importlib.util
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
FINAL_1_8_0 = HERE / "history/map_1_8_0"
WILSON = "wilson_majorana"
OVERLAP = "adjoint_overlap"


def module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    result = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(result)
    return result


manager = module("physical_manager", HERE / "manage.py")
coord = module("physical_coordination", ROOT / "coordination/manage.py")


def read(path):
    return json.loads(path.read_bytes(), parse_float=Fraction)


def by_id(records):
    return {node["id"]: node for node in records}


class PhysicalSuppliers(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.ledger = read(FINAL_1_8_0 / "ledger.json")
        cls.baseline = manager.physical_ledger(False)
        cls.before = manager.physical_baseline("assessment.json")
        cls.old = manager.physical_baseline("ledger.json")
        cls.raw = (FINAL_1_8_0 / "assessment.json").read_bytes()
        cls.after = json.loads(cls.raw, parse_float=Fraction)
        cls.routes = set(cls.before["route_scores"])

    def test_frozen_and_current_products(self):
        for ledger, folder in [(self.old, manager.PHYSICAL_BASE), (self.ledger, FINAL_1_8_0)]:
            self.assertEqual(manager.validate(ledger), [])
            for name, value in manager.products(ledger).items():
                self.assertEqual((folder / name).read_bytes(), value.encode(), name)
        self.assertEqual(manager.git_blob((manager.PHYSICAL_BASE / "project.json").read_bytes()),
                         "ede89efeb58483f534f42d2a971370462706c76d")
        self.assertEqual(self.ledger, manager.physical_ledger())
        self.assertEqual(self.after["assessment_state"],
                         "reviewed" if manager.PHYSICAL_CODE_REVIEW else "proposed")

    def test_all_original_obligations_preserved(self):
        originals = by_id(self.old["milestones"])
        for ledger in [self.baseline, self.ledger]:
            self.assertEqual(ledger["routes"], self.old["routes"])
            self.assertEqual(ledger["categories"], self.old["categories"])
            self.assertEqual(ledger["assessment_updates"], self.old["assessment_updates"])
            self.assertEqual(ledger["evidence"][:len(self.old["evidence"])], self.old["evidence"])
            self.assertEqual(len(ledger["milestones"]), 75)
            self.assertEqual(set(originals), set(by_id(ledger["milestones"])))
            for m in ledger["milestones"]:
                projected = dict(m)
                if m["id"] in ("D02", "E07", "E10"):
                    for key in ("credit_divisor", "credit_conjunction", "credit_parts"):
                        del projected[key]
                self.assertEqual(projected, originals[m["id"]], m["id"])
            atoms = [p for m in ledger["milestones"] for p in manager.atomic_entries(m)]
            self.assertEqual(len(atoms), 89)
            self.assertEqual(sum(weight for _, weight in atoms), 100)
            self.assertEqual(len({p["id"] for p, _ in atoms}), 89)
            for part, _ in atoms:
                self.assertEqual(set(part["routes"]), self.routes)
                self.assertFalse(any("grade" in state for state in part["routes"].values()))

    def test_no_new_proof_replay(self):
        prior = manager.assess(self.baseline)
        for field in ("route_scores", "route_scores_rational", "main_only_route_scores",
                      "main_only_route_scores_rational", "route_credit_breakdown", "status_counts",
                      "cross_route_coverage", "main_only_cross_route_coverage", "main_publication",
                      "graded_status_reassessments", "assessment_updates"):
            self.assertEqual(self.before[field], prior[field], field)
        for original, group in zip(self.before["categories"], prior["categories"]):
            self.assertEqual(group["scores"], original["scores"])
        for m in self.baseline["milestones"]:
            if m["id"] not in ("D02", "E07", "E10"):
                continue
            for child in m["credit_parts"]:
                for route, state in child["routes"].items():
                    for key in ("status", "closure_evidence"):
                        self.assertEqual(state[key], m["routes"][route][key])

    def test_independent_weighted_count_and_scoped_changes(self):
        accepted = {(WILSON, "D02.1"): Fraction(2, 5), (OVERLAP, "D02.1"): Fraction(2, 5),
                    (WILSON, "E07.1"): Fraction(1, 5), (WILSON, "E10.1"): Fraction(1, 5),
                    (OVERLAP, "E07.1"): Fraction(1, 5), (OVERLAP, "E10.1"): Fraction(1, 5)}
        recorded = {}
        for route in self.routes:
            credit = completed = available = Fraction(0)
            evidence = by_id(self.ledger["evidence"])
            for m in self.ledger["milestones"]:
                for p, weight in manager.atomic_entries(m):
                    state = p["routes"][route]
                    grade = {"complete": 1, "partial": Fraction(1, 2), "open": 0, "blocked": 0}[state["status"]]
                    credit += weight * grade
                    if all(evidence[r["source"]]["availability"] == "assessed_main" for r in state["closure_evidence"]):
                        available += weight * grade
                    if state["status"] == "complete":
                        completed += weight
                        if m["id"] in ("D02", "E07", "E10"):
                            recorded[route, p["id"]] = weight
                            kinds = {evidence[r["source"]]["kind"] for r in state["closure_evidence"]}
                            self.assertEqual(kinds, {"scope_review", "proof_note"})
            self.assertEqual(self.after["route_scores"][route], credit)
            self.assertEqual(self.after["main_only_route_scores"][route], available)
            self.assertEqual(self.after["route_credit_breakdown"][route]["completed_weight"], completed)
            self.assertEqual(credit - self.before["route_scores"][route],
                             sum(w / 2 for (r, _), w in accepted.items() if r == route))
        self.assertEqual(recorded, accepted)
        self.assertEqual(self.after["route_scores"][WILSON], Fraction(141, 2))
        self.assertEqual(self.after["route_scores"][OVERLAP], Fraction(354, 5))
        self.assertEqual(self.after["headline_score"], Fraction(354, 5))
        self.assertEqual(self.after["cross_route_coverage"], Fraction(354, 5))

    def test_scope_and_review_pins(self):
        plan = manager.physical_plan()
        text = " ".join((HERE / "physical_suppliers_1_8.md").read_text().split())
        for spec in plan["criteria"].values():
            for clause in spec["acceptance"] + spec["remaining_clauses"] + [spec["remaining_scope"]]:
                self.assertIn(clause, text)
        sources = by_id(self.ledger["evidence"])
        for packet in [*plan["packets"].values(), *manager.edge_plan()["packets"].values()]:
            for item in packet["sources"].values():
                path = item["path"]
                source = sources[packet["commit"] + ":" + path]
                self.assertEqual(source["availability"], "assessed_main")
                self.assertEqual(source["blob_sha"], manager.git_blob((ROOT / path).read_bytes()))
                self.assertEqual(source["blob_sha"], item["blob_sha"])
        review = self.ledger["scoring_revision"]["scope_review"]
        self.assertEqual(sources[review]["kind"], "scope_review")
        self.assertEqual(sources[review]["commit"], plan["main"])
        extra = self.ledger["scoring_revision"]["overlap_edge_update"]
        self.assertEqual(sources[extra["scope_review"]]["commit"], self.ledger["assessed_main"])
        self.assertEqual(sources[extra["scope_review"]]["kind"], "scope_review")

    def test_exact_predecessor_and_two_new_decisions(self):
        prior = manager.initial_physical_ledger()
        previous = manager.assess(prior)
        for record, pin in ((prior, "fd12a3c91c1574673a86d51a9e9b96839f2896dc"),
                            (previous, "c99de3cc6cbbd89275cbd505785a2b375636b4dd")):
            self.assertEqual(manager.git_blob((manager.exact_json(record) + "\n").encode()), pin)
        self.assertEqual(previous["route_scores"][OVERLAP], Fraction(353, 5))
        self.assertEqual(previous["headline_score"], Fraction(353, 5))
        self.assertEqual(coord.validate_physical_assessment(previous, self.routes), self.before)
        old_decisions = prior["scoring_revision"]["proof_decisions"]
        new_decisions = self.ledger["scoring_revision"]["proof_decisions"]
        self.assertEqual(new_decisions[:-2], old_decisions)
        self.assertEqual([(d["route"], d["atom"]) for d in new_decisions[-2:]],
                         [(OVERLAP, "E07.1"), (OVERLAP, "E10.1")])
        for first, second in zip(prior["milestones"], self.ledger["milestones"]):
            if first["id"] not in {"E07", "E10"}:
                self.assertEqual(first, second)
                continue
            for i in range(2):
                left, right = first["credit_parts"][i], second["credit_parts"][i]
                for route in self.routes - {OVERLAP}:
                    self.assertEqual(left["routes"][route], right["routes"][route])
                if i:
                    self.assertEqual(left["routes"][OVERLAP]["status"], "partial")
                    self.assertEqual(right["routes"][OVERLAP],
                                     dict(left["routes"][OVERLAP], next_action=right["routes"][OVERLAP]["next_action"]))
        for key in ("route_scores", "main_only_route_scores"):
            self.assertEqual(self.after[key], dict(previous[key], adjoint_overlap=previous[key][OVERLAP]+Fraction(1, 5)))
        for key in ("cross_route_coverage", "main_only_cross_route_coverage"):
            self.assertEqual(previous[key], self.after[key])

    def test_reject_mixed_review_vintages(self):
        for name in ("proof", "review", "previous", "implementation", "initial", "date", "reorder", "repeat"):
            data = copy.deepcopy(self.after)
            rev = data["scoring_revision"]
            update = rev["overlap_edge_update"]
            last = rev["proof_decisions"][-1]
            if name == "proof":
                last["proof_commit"] = update["previous_main"]
            elif name == "review":
                last["scope_review"] = rev["scope_review"]
            elif name == "previous":
                update["previous_assessment_blob"] = rev["previous_assessment_blob"]
            elif name == "implementation":
                rev.update(review_status="accepted", distinct_code_review="accepted",
                           implementation_review=update["previous_implementation_review"])
                data["assessment_state"] = "reviewed"
            elif name == "initial":
                update["previous_implementation_review"]["commit"] = "f" * 40
            elif name == "date":
                rev["date"] = "2026-11-30"
            elif name == "reorder":
                rev["proof_decisions"].reverse()
            else:
                rev["proof_decisions"][-1] = rev["proof_decisions"][-2]
            with self.subTest(name=name), self.assertRaises(coord.Invalid):
                coord.validate_physical_assessment(data, self.routes)

    def test_reject_unreviewed_ledger_changes(self):
        for mutation in ("endpoint", "dependency", "grade", "invalid_domain", "weight", "promotion", "duplicate",
                         "delete", "wrong_proof", "open_review", "old_history", "invented_code_review"):
            with self.subTest(mutation=mutation):
                ledger = copy.deepcopy(self.ledger)
                decisions = ledger["scoring_revision"]["proof_decisions"]
                parent = by_id(ledger["milestones"])["D02"]
                leaf, remainder = parent["credit_parts"]
                if mutation == "endpoint":
                    parent["acceptance"].pop()
                elif mutation == "dependency":
                    parent["dependencies"].pop()
                elif mutation == "grade":
                    remainder["routes"][WILSON]["grade"] = Fraction(3, 4)
                elif mutation == "invalid_domain":
                    leaf["acceptance"].pop()
                elif mutation == "weight":
                    leaf["credit_units"] += 1
                    remainder["credit_units"] -= 1
                elif mutation == "promotion":
                    remainder["routes"][OVERLAP]["status"] = "complete"
                elif mutation == "duplicate":
                    decisions.append(copy.deepcopy(decisions[0]))
                elif mutation == "delete":
                    decisions.pop()
                elif mutation == "wrong_proof":
                    decisions[0]["proof_commit"] = decisions[1]["proof_commit"]
                elif mutation == "open_review":
                    source = by_id(ledger["evidence"])[decisions[0]["scope_review"]]
                    source["availability"] = "open_pull_request"
                elif mutation == "old_history":
                    ledger["assessment_updates"].pop()
                else:
                    ledger["scoring_revision"]["implementation_review"] = {"reviewer": "/root"}
                self.assertTrue(manager.validate(ledger))

    def test_independent_coordination_rejects_bad_arithmetic(self):
        self.assertEqual(coord.validate_physical_assessment(self.after, self.routes), self.before)
        for mutation in ("copied_score", "proof", "grade", "weight", "main", "coverage", "historical", "review"):
            with self.subTest(mutation=mutation):
                data = copy.deepcopy(self.after)
                rev = data["scoring_revision"]
                if mutation == "copied_score":
                    data["route_scores"][OVERLAP] += Fraction(1, 5)
                elif mutation == "proof":
                    rev["proof_decisions"].append(copy.deepcopy(rev["proof_decisions"][0]))
                elif mutation == "grade":
                    data["refined_milestones"]["D02"]["atomic_part_route_grades"]["D02.2"][OVERLAP] = "1"
                elif mutation == "weight":
                    rev["proof_decisions"][0]["weight"] *= 2
                elif mutation == "main":
                    data["main_only_route_scores"][WILSON] -= Fraction(1, 10)
                elif mutation == "coverage":
                    data["cross_route_coverage"] -= Fraction(1, 10)
                elif mutation == "historical":
                    data["graded_status_reassessments"].pop()
                else:
                    rev["scope_review"] = rev["criteria"]
                with self.assertRaises(coord.Invalid):
                    coord.validate_physical_assessment(data, self.routes)

    def test_published_commit_tree_path_and_blob(self):
        pins = module("physical_pins", HERE / "published_pin.py")
        if manager.PHYSICAL_CODE_REVIEW:
            record = manager.PHYSICAL_CODE_REVIEW
            pin = read(ROOT / pins.EDGE_REVIEW_PIN)
            content = (ROOT / record["path"]).read_bytes()
            commit, path, blob = record["commit"], record["path"], record["blob_sha"]
            pins.verify_review(record, edge=True)
        else:
            # Use a real, already-published decision while code review is pending.
            import subprocess
            commit = subprocess.check_output(["git", "-C", str(ROOT), "rev-parse", "HEAD"], text=True).strip()
            path = "n1/milestones/physical_suppliers_scope_1_8.md"
            content = (ROOT / path).read_bytes()
            blob = manager.git_blob(content)
            pin = pins.export(commit, path)
        pins.verify(pin, commit, path, blob, content)
        for other in ("f" * 40, self.old["assessed_main"]):
            with self.assertRaisesRegex(ValueError, "published commit"):
                pins.verify(pin, other, path, blob, content)
        other_path = "n1/milestones/workflow.md"
        other_body = (ROOT / other_path).read_bytes()
        with self.assertRaises(ValueError):
            pins.verify(pin, commit, path, manager.git_blob(other_body), other_body)
        with self.assertRaises(ValueError):
            pins.verify(pin, commit, other_path, blob, content)
        for index in range(len(pin["trees"])):
            broken = copy.deepcopy(pin)
            broken["trees"][index] = broken["trees"][index][4:]
            with self.assertRaisesRegex(ValueError, "tree mismatch"):
                pins.verify(broken, commit, path, blob, content)

    def test_pin_substitution_fails_in_both_validators(self):
        record = manager.PHYSICAL_CODE_REVIEW or {
            "reviewer": "/root/independent", "path": "n1/milestones/workflow.md",
            "blob_sha": manager.git_blob((HERE / "workflow.md").read_bytes()),
            "candidate": self.ledger["assessed_main"],
        }
        for other in ("f" * 40, self.old["assessed_main"]):
            with patch.object(manager, "PHYSICAL_CODE_REVIEW", dict(record, commit=other)):
                bad = manager.physical_ledger()
                self.assertTrue(manager.validate(bad))
                with self.assertRaises(coord.Invalid):
                    coord.validate_physical_assessment(manager.assess(bad), self.routes)

    def test_coordination_integration(self):
        # Run the same published validation on the immutable 1.8 source and copy.
        # The verifier follows the real repository for every pin and input except
        # the canonical assessment, which at this historical step is the 1.8 file.
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        (root / "coordination").symlink_to(ROOT / "coordination", target_is_directory=True)
        folder = root / "n1/milestones"
        folder.mkdir(parents=True)
        for item in HERE.iterdir():
            original = (FINAL_1_8_0 / item.name) if item.name == "assessment.json" else item
            (folder / item.name).symlink_to(original, target_is_directory=original.is_dir())
        historical = patch.object(coord, "ROOT", root)
        historical.start()
        self.addCleanup(historical.stop)
        project = read(FINAL_1_8_0 / "project.json")
        tasks = read(ROOT / "coordination/tasks.json")
        self.assertIn("overlap_edge_update", self.after["scoring_revision"])
        coord.validate(project, self.after, tasks, self.raw, published=True)
        self.assertIn("New completions", coord.render(project, self.after, tasks))
        # Exercise the new assessment even before its canonical commit and PR pins exist.
        source = project["milestone_source"]
        source.update(pending_pins=["commit", "pull_request"], commit=coord.PLACEHOLDER_COMMIT,
                      pull_request=0, assessment_blob=manager.git_blob(self.raw),
                      assessed_main=self.ledger["assessed_main"], proof_commit=self.ledger["assessed_main"])
        coord.validate(project, self.after, tasks, self.raw)
        with self.assertRaises(coord.Invalid):
            coord.validate(project, self.after, tasks, self.raw, published=True)
        altered = self.raw + b" "
        source["assessment_blob"] = manager.git_blob(altered)
        with self.assertRaises(coord.Invalid):
            coord.validate(project, self.after, tasks, altered)


if __name__ == "__main__":
    unittest.main(verbosity=2)
