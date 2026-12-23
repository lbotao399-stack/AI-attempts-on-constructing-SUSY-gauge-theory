"""Recount local-product awards and try substitutions on both sides of publication."""
from __future__ import annotations

import copy
from fractions import Fraction
import importlib.util
import json
from pathlib import Path
import unittest
import tempfile
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PRIOR = HERE / "history/map_1_8_0"
FINAL_1_9_0 = HERE / "history/map_1_9_0"
ACTIVE = ("wilson_majorana", "adjoint_overlap")
NATIVE = ("native_original", "native_corners")
PARENTS = {"D03", "E12", "E13"}


def module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    result = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(result)
    return result


manager = module("product_scoring", HERE / "manage.py")
coord = module("product_coordination", ROOT / "coordination/manage.py")
pins = module("product_pins", HERE / "published_pin.py")


def read(path):
    return json.loads(path.read_bytes(), parse_float=Fraction)


def index(records):
    return {r["id"]: r for r in records}


def leaves(node, budget):
    if "credit_parts" not in node:
        yield node, budget
        return
    allocated = 0
    for child in node["credit_parts"]:
        weight = Fraction(child["credit_units"], node["credit_divisor"])
        allocated += weight
        yield from leaves(child, weight)
    if allocated != budget:
        raise AssertionError(node["id"])


class LocalProducts(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.old = read(PRIOR / "ledger.json")
        cls.before = read(PRIOR / "assessment.json")
        cls.neutral = manager.local_products_ledger(False)
        cls.ledger = read(FINAL_1_9_0 / "ledger.json")
        cls.raw = (FINAL_1_9_0 / "assessment.json").read_bytes()
        cls.after = json.loads(cls.raw, parse_float=Fraction)
        cls.plan = read(HERE / "local_products_1_9.json")
        cls.routes = set(ACTIVE + NATIVE)

    def test_exact_history_and_rendered_products(self):
        for folder, ledger in ((PRIOR, self.old), (FINAL_1_9_0, self.ledger)):
            self.assertEqual(manager.validate(ledger), [])
            for name, text in manager.products(ledger).items():
                self.assertEqual(text.encode(), (folder / name).read_bytes(), name)
        self.assertEqual(self.ledger, manager.local_products_ledger())
        self.assertEqual(self.old, manager.physical_ledger())
        self.assertEqual(self.ledger["scoring_revision"]["prior_graded_revision"], self.old["scoring_revision"])
        self.assertEqual(self.ledger["scoring_revision_history"],
                         self.old["scoring_revision_history"] + [self.old["scoring_revision"]])
        self.assertEqual(self.after["assessment_state"],
                         "reviewed" if manager.PRODUCT_CODE_REVIEW else "proposed")
        self.assertEqual(manager.git_blob((PRIOR / "project.json").read_bytes()),
                         "74f917fbf9552791e5eb693fd80c05f0b63326ae")
        source = read(PRIOR / "project.json")["milestone_source"]
        self.assertEqual(source["commit"], "88a08385a8742909e78b3ba0e1395973ad8816a8")
        pins.verify(read(ROOT / "coordination/physical_assessment_pin_1_8.json"), source["commit"],
                    source["assessment_path"], source["assessment_blob"], (PRIOR / "assessment.json").read_bytes())

    def test_endpoints_and_exact_budgets(self):
        originals = index(self.old["milestones"])
        for ledger in self.neutral, self.ledger:
            for key in ("routes", "categories", "assessment_updates", "scoring", "unscored_guardrails"):
                self.assertEqual(ledger[key], self.old[key], key)
            self.assertEqual(ledger["evidence"][:len(self.old["evidence"])], self.old["evidence"])
            self.assertEqual(len(ledger["milestones"]), 75)
            self.assertEqual(set(index(ledger["milestones"])), set(originals))
            atoms = {}
            for m in ledger["milestones"]:
                parent = dict(m)
                if m["id"] in PARENTS:
                    self.assertEqual(parent.pop("credit_divisor"), 5)
                    self.assertTrue(parent.pop("credit_conjunction"))
                    first, second = parent.pop("credit_parts")
                    self.assertEqual((first["credit_units"], second["credit_units"]), (2, 8))
                    self.assertEqual(second["depends_on_parts"], [first["id"]])
                    self.assertEqual(second["acceptance"], parent["acceptance"] + [second["scope_boundary"]])
                self.assertEqual(parent, originals[m["id"]])
                for p, weight in leaves(m, m["weight"]):
                    self.assertGreater(weight, 0)
                    self.assertNotIn(p["id"], atoms)
                    atoms[p["id"]] = weight
                    self.assertEqual(set(p["routes"]), self.routes)
                    self.assertFalse(any("grade" in state for state in p["routes"].values()))
            self.assertEqual(len(atoms), 92)
            self.assertEqual(sum(atoms.values()), 100)
            self.assertEqual([sum(w for k, w in atoms.items() if k[0] == c) for c in "ABCDEF"],
                             [10, 10, 25, 20, 20, 15])

    def test_without_proofs(self):
        replay = manager.assess(self.neutral)
        for key in ("route_scores", "route_scores_rational", "main_only_route_scores",
                    "main_only_route_scores_rational", "route_credit_breakdown", "status_counts",
                    "cross_route_coverage", "main_only_cross_route_coverage", "main_publication",
                    "graded_status_reassessments", "assessment_updates", "headline_score", "main_only_headline_score"):
            self.assertEqual(self.before[key], replay[key], key)
        for group, prior in zip(replay["categories"], self.before["categories"]):
            self.assertEqual(group["scores"], prior["scores"])
        for m in self.neutral["milestones"]:
            if m["id"] in PARENTS:
                for p in m["credit_parts"]:
                    for route, state in p["routes"].items():
                        for key in ("status", "closure_evidence"):
                            self.assertEqual(state[key], m["routes"][route][key])
        self.assertEqual(self.neutral["scoring_revision"]["proof_decisions"], [])

    def test_recount_from_each_route_and_leaf(self):
        evidence = index(self.ledger["evidence"])
        old = index(self.neutral["milestones"])
        changes = set()
        for route in self.routes:
            grades = {"complete": 1, "partial": Fraction(1, 2), "open": 0, "blocked": 0}
            points = complete = main = Fraction(0)
            category = {key: Fraction(0) for key in "ABCDEF"}
            for m in self.ledger["milestones"]:
                previous = dict((k["id"], k["routes"][route]) for k, _ in leaves(old[m["id"]], m["weight"]))
                for p, weight in leaves(m, m["weight"]):
                    state = p["routes"][route]
                    grade = grades[state["status"]]
                    prior = previous[p["id"]]
                    points += weight * grade
                    category[m["id"][0]] += weight * grade
                    if grade == 1:
                        complete += weight
                    if all(evidence[r["source"]]["availability"] == "assessed_main"
                           for r in state["closure_evidence"]):
                        main += weight * grade
                    if prior["status"] != state["status"]:
                        self.assertEqual((prior["status"], state["status"], weight),
                                         ("partial", "complete", Fraction(2, 5)))
                        changes.add((route, p["id"]))
                    elif route in NATIVE or m["id"] not in PARENTS:
                        self.assertEqual(prior, state)
                    else:
                        self.assertEqual(state, dict(prior, next_action=state["next_action"]))
            self.assertEqual(self.after["route_scores"][route], points)
            self.assertEqual(self.after["main_only_route_scores"][route], main)
            self.assertEqual(self.after["route_credit_breakdown"][route],
                             dict(completed_weight=complete, graded_incomplete_credit=points-complete))
            for c in self.after["categories"]:
                self.assertEqual(c["scores"][route], category[c["id"]])
            for key in ("route_scores", "main_only_route_scores"):
                self.assertEqual(self.after[key][route]-self.before[key][route],
                                 Fraction(3, 5) if route in ACTIVE else 0)
        self.assertEqual(changes, {(route, parent+".1") for route in ACTIVE for parent in PARENTS})
        self.assertEqual([self.after["route_scores"][r] for r in ACTIVE], [Fraction(711, 10), Fraction(357, 5)])
        self.assertEqual([self.after["route_credit_breakdown"][r]["completed_weight"] for r in ACTIVE],
                         [Fraction(1062, 25), Fraction(214, 5)])
        for key in ("headline_score", "main_only_headline_score", "cross_route_coverage", "main_only_cross_route_coverage"):
            self.assertEqual(self.after[key], Fraction(357, 5))
        self.assertEqual(self.after["explicit_grade_count"], 0)

    def test_source_bytes_clauses_and_reviews(self):
        plan = self.plan
        sources = index(self.ledger["evidence"])
        rev = self.ledger["scoring_revision"]
        self.assertEqual(manager.git_blob((HERE / "local_products_1_9.json").read_bytes()),
                         "7b9b94e5e071c1d98488bdcff50b33c2c11051e6")
        text = " ".join((HERE / "local_products_1_9.md").read_text().split())
        for spec in plan["criteria"].values():
            for clause in spec["acceptance"] + [spec["remaining_scope"]]:
                self.assertIn(clause, text)
        review = (HERE / "local_products_scope_1_9.md").read_text()
        self.assertIn(rev["criterion_reviewer"], review)
        self.assertEqual(rev["criteria"], plan["main"] + ":n1/milestones/local_products_1_9.md")
        self.assertEqual(rev["scope_review"], plan["main"] + ":n1/milestones/local_products_scope_1_9.md")
        ids = {}
        for packet in plan["packets"].values():
            for key, item in packet["sources"].items():
                self.assertNotIn(key, ids)
                ids[key] = packet["commit"] + ":" + item["path"]
                source = sources[ids[key]]
                self.assertEqual(source["commit"], packet["commit"])
                self.assertEqual(source["availability"], "assessed_main")
                self.assertEqual(source["blob_sha"], item["blob_sha"])
                self.assertEqual(source["blob_sha"], manager.git_blob((ROOT / item["path"]).read_bytes()))
        self.assertEqual(len(rev["proof_decisions"]), 6)
        parts = index(p for m in self.ledger["milestones"] for p, _ in leaves(m, m["weight"]))
        for row, decision in zip(plan["decisions"], rev["proof_decisions"]):
            proof = plan["packets"][row["packet"]]["commit"]
            self.assertIn(proof, review)
            self.assertIn(row["reviewer"], review)
            self.assertEqual(decision, dict(route=row["route"], atom=row["atom"], proof_commit=proof,
                                           scope_review=rev["scope_review"], reviewer=row["reviewer"],
                                           weight=Fraction(2, 5), prior_grade=Fraction(1, 2), grade=1))
            state = parts[row["atom"]]["routes"][row["route"]]
            self.assertEqual(state["hypothesis_checks"], row["hypotheses"])
            self.assertEqual(state["excluded_claims"], [row["excluded"]])
            refs = state["closure_evidence"]
            self.assertEqual([r["source"] for r in refs], [ids[k] for k in row["references"]] + [rev["scope_review"]])
            self.assertEqual(refs[-1]["sections"], row["scope_section"])
            self.assertEqual(sources[refs[-1]["source"]]["kind"], "scope_review")
            self.assertTrue(any(sources[r["source"]]["kind"] == "proof_note"
                                and sources[r["source"]]["commit"] == proof for r in refs))
            for ref in refs[:-1]:
                if sources[ref["source"]]["commit"] != proof:
                    self.assertEqual(row["packet"], "overlap")
                    self.assertEqual(ref["source"], ids["wilson_local_products_dec23"])
                    self.assertEqual(ref["sections"], "Sections 2 and 5, finite slot algebra only")

    def test_reject_ledger_mutations(self):
        for name in ("parent", "remainder", "prior", "allocation", "promotion", "grade", "basis",
                     "native", "missing", "duplicate", "proof", "review", "status", "old", "tree"):
            with self.subTest(name=name):
                bad = copy.deepcopy(self.ledger)
                m = index(bad["milestones"])["E12"]
                first, second = m["credit_parts"]
                state = first["routes"][ACTIVE[0]]
                rev = bad["scoring_revision"]
                if name == "parent":
                    m["acceptance"].pop()
                elif name == "remainder":
                    second["acceptance"].pop(0)
                elif name == "prior":
                    rev["prior_graded_revision"]["proof_decisions"].pop()
                elif name == "allocation":
                    first["credit_units"] += 1
                    second["credit_units"] -= 1
                elif name == "promotion":
                    second["routes"][ACTIVE[0]]["status"] = "complete"
                elif name == "grade":
                    second["routes"][ACTIVE[1]]["grade"] = Fraction(3, 4)
                elif name == "basis":
                    state["hypothesis_checks"].clear()
                elif name == "native":
                    first["routes"][NATIVE[0]] = state
                elif name == "missing":
                    rev["proof_decisions"].pop()
                elif name == "duplicate":
                    rev["proof_decisions"].append(rev["proof_decisions"][0])
                elif name == "proof":
                    state["closure_evidence"].clear()
                elif name == "review":
                    index(bad["evidence"])[rev["scope_review"]]["availability"] = "open_pull_request"
                elif name == "status":
                    rev["implementation_review"] = rev["prior_graded_revision"]["implementation_review"]
                elif name == "old":
                    bad["assessment_updates"].pop()
                else:
                    bad["assessed_main_tree"] = "d" * 40
                self.assertTrue(manager.validate(bad))

    def test_coordination_rejects_arithmetic_and_scope_mutations(self):
        self.assertEqual(coord.validate_local_products_assessment(self.after, self.routes), self.before)
        for name in ("coverage", "count", "completed", "half", "prior", "grade", "boolean", "native",
                     "main", "proof", "reviewer", "review", "path", "criteria", "plan", "order",
                     "duplicate", "extra", "omission", "history", "status", "date", "weights"):
            with self.subTest(name=name):
                bad = copy.deepcopy(self.after)
                rev = bad["scoring_revision"]
                decisions = rev["proof_decisions"]
                first = decisions[0]
                if name == "coverage":
                    bad["cross_route_coverage"] += Fraction(1, 5)
                elif name == "count":
                    bad["atomic_gate_count"] -= 1
                elif name == "completed":
                    bad["route_credit_breakdown"][ACTIVE[1]]["completed_weight"] += Fraction(1, 5)
                elif name == "half":
                    bad["refined_milestones"]["E12"]["atomic_part_route_grades"]["E12.2"][ACTIVE[0]] = "1"
                elif name == "prior":
                    first["prior_grade"] = 0
                elif name == "grade":
                    first["grade"] = Fraction(3, 4)
                elif name == "boolean":
                    first["grade"] = True
                elif name == "native":
                    first["route"] = NATIVE[0]
                elif name == "main":
                    bad["main_only_route_scores"][ACTIVE[0]] -= Fraction(1, 5)
                elif name == "proof":
                    first["proof_commit"] = decisions[-1]["proof_commit"]
                elif name == "reviewer":
                    first["reviewer"] = decisions[-1]["reviewer"]
                elif name == "review":
                    first["scope_review"] = rev["criteria"]
                elif name == "path":
                    rev["previous_assessment_path"] = "assessment.json"
                elif name == "criteria":
                    rev["criteria"] = rev["prior_graded_revision"]["criteria"]
                elif name == "plan":
                    rev["criteria_and_decisions_blob"] = "a" * 40
                elif name == "order":
                    decisions.reverse()
                elif name == "duplicate":
                    decisions.append(first)
                elif name == "extra":
                    first["double"] = True
                elif name == "omission":
                    decisions.pop()
                elif name == "history":
                    rev["prior_graded_revision"]["proof_decisions"].pop()
                elif name == "status":
                    rev["implementation_review"] = rev["prior_graded_revision"]["implementation_review"]
                elif name == "date":
                    rev["date"] = "2026-12-20"
                else:
                    first["weight"] = Fraction(4, 5)
                with self.assertRaises(coord.Invalid):
                    coord.validate_local_products_assessment(bad, self.routes)

    def test_review_receipt_cannot_be_substituted(self):
        prior = self.old["scoring_revision"]["implementation_review"]
        original = manager.PRODUCT_CODE_REVIEW
        if original:
            pins.verify_review(original, products=True)
        else:
            original = dict(prior, candidate=self.plan["main"], reviewer="/root/map19_implementation",
                            path=pins.PRODUCT_REVIEW_PATH)
        with self.assertRaises(ValueError):
            pins.verify_review(prior, products=True)
        for key, value in dict(candidate="c"*40, reviewer="/root/other", path=prior["path"],
                               commit=self.plan["main"], blob_sha="d"*40).items():
            with self.subTest(key=key), patch.object(manager, "PRODUCT_CODE_REVIEW", dict(original, **{key: value})):
                forged = manager.local_products_ledger()
                self.assertTrue(manager.validate(forged))
                with self.assertRaises(coord.Invalid):
                    coord.validate_local_products_assessment(manager.assess(forged), self.routes)

    def test_canonical_membership_in_git(self):
        if manager.PRODUCT_CODE_REVIEW:
            pin = read(ROOT / "coordination/local_products_assessment_pin_1_9.json")
            source = read(FINAL_1_9_0 / "project.json")["milestone_source"]
            content = self.raw
        else:
            pin = read(ROOT / "coordination/physical_assessment_pin_1_8.json")
            source = read(PRIOR / "project.json")["milestone_source"]
            content = (PRIOR / "assessment.json").read_bytes()
        commit, path, blob = source["commit"], source["assessment_path"], source["assessment_blob"]
        pins.verify(pin, commit, path, blob, content)
        for args in [(self.plan["main"], path, blob, content),
                     (commit, path, blob, content + b" "),
                     (commit, "coordination/assessment.json", blob, content),
                     (commit, path, "f"*40, content)]:
            with self.assertRaises(ValueError):
                pins.verify(pin, *args)
        for i in range(len(pin["trees"])):
            broken = copy.deepcopy(pin)
            broken["trees"][i] = broken["trees"][i][4:]
            with self.assertRaises(ValueError):
                pins.verify(broken, commit, path, blob, content)

    def test_coordination_integration(self):
        # Exercise publication at the frozen 1.9 step. All other inputs and
        # membership proofs are still the actual repository files.
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        (root / "coordination").symlink_to(ROOT / "coordination", target_is_directory=True)
        folder = root / "n1/milestones"
        folder.mkdir(parents=True)
        for item in HERE.iterdir():
            original = (FINAL_1_9_0 / item.name) if item.name == "assessment.json" else item
            (folder / item.name).symlink_to(original, target_is_directory=original.is_dir())
        historical = patch.object(coord, "ROOT", root)
        historical.start()
        self.addCleanup(historical.stop)
        project, tasks = read(FINAL_1_9_0 / "project.json"), read(ROOT / "coordination/tasks.json")
        snapshot, raw = self.after, self.raw
        source = project["milestone_source"]
        if manager.PRODUCT_CODE_REVIEW is None:
            self.assertEqual(snapshot, self.before)
            self.assertEqual(raw, (PRIOR / "assessment.json").read_bytes())
            with self.assertRaises(coord.Invalid):
                coord.validate(project, snapshot, tasks, raw, published=True)
        else:
            self.assertEqual(raw, self.raw)
            coord.validate(project, snapshot, tasks, raw, published=True)
            for key, value in [("commit", self.plan["main"]), ("proof_commit", source["commit"])]:
                other = copy.deepcopy(project)
                other["milestone_source"][key] = value
                with self.assertRaises(coord.Invalid):
                    coord.validate(other, snapshot, tasks, raw, published=True)
        source.update(pending_pins=["commit", "pull_request"], commit=coord.PLACEHOLDER_COMMIT,
                      pull_request=0, assessment_blob=manager.git_blob(self.raw),
                      proof_commit=self.plan["main"], assessed_main=self.plan["main"])
        coord.validate(project, self.after, tasks, self.raw)
        report = coord.render(project, self.after, tasks)
        for snippet in ("local_products_1_9.md", "local_products_scope_1_9.md", "92 atomic gates",
                        "D03.1, E12.1, E13.1", "71.1/100", "71.4/100"):
            self.assertIn(snippet, report)
        with self.assertRaises(coord.Invalid):
            coord.validate(project, self.after, tasks, self.raw, published=True)
        altered = self.raw + b" "
        source["assessment_blob"] = manager.git_blob(altered)
        with self.assertRaises(coord.Invalid):
            coord.validate(project, self.after, tasks, altered)


if __name__ == "__main__":
    unittest.main(verbosity=2)
