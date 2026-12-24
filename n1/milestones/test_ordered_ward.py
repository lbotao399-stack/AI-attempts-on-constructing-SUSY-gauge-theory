"""Independent replay, absolute nested budgets and negative tests for the Ward decisions."""
import copy
from fractions import Fraction
import json
from pathlib import Path
import runpy
import tempfile
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BEFORE = HERE / "history/map_1_9_0"
FINAL = HERE / "history/map_1_10_0"
# Share only file loading and the independent recursive budget counter.
helpers = runpy.run_path(str(HERE / "test_local_products.py"))
read, index, leaves = (helpers[key] for key in ("read", "index", "leaves"))
manager, coord, pins = (helpers[key] for key in ("manager", "coord", "pins"))
ACTIVE = ("wilson_majorana", "adjoint_overlap")
NATIVE = ("native_original", "native_corners")
UNITS = {"D03.2": (2, 6), "E08": (2, 8), "E14": (1, 4), "E15": (1, 4), "E16": (1, 4)}
GRADES = {"complete": 1, "partial": Fraction(1, 2), "open": 0, "blocked": 0}


def nodes(ledger):
    def walk(node):
        yield node
        for part in node.get("credit_parts", []):
            yield from walk(part)

    return index(p for m in ledger["milestones"] for p in walk(m))


def atoms(ledger):
    found = [(p["id"], (p, w)) for m in ledger["milestones"] for p, w in leaves(m, m["weight"])]
    if len(dict(found)) != len(found):
        raise AssertionError("duplicate leaf")
    return dict(found)


class OrderedWard(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.old = read(BEFORE / "ledger.json")
        cls.before = read(BEFORE / "assessment.json")
        cls.neutral = manager.ordered_ward_ledger(False)
        cls.ledger = read(FINAL / "ledger.json")
        cls.raw = (FINAL / "assessment.json").read_bytes()
        cls.after = json.loads(cls.raw, parse_float=Fraction)
        cls.plan = read(HERE / "ordered_ward_1_10.json")
        cls.routes = set(NATIVE + ACTIVE)

    def test_pinned_history_and_generated_bytes(self):
        self.assertEqual(self.old, manager.local_products_ledger())
        self.assertEqual(self.ledger, manager.ordered_ward_ledger())
        self.assertEqual(self.ledger["scoring_revision"]["prior_graded_revision"], self.old["scoring_revision"])
        self.assertEqual(self.ledger["scoring_revision_history"],
                         self.old["scoring_revision_history"] + [self.old["scoring_revision"]])
        for folder, document in ((BEFORE, self.old), (FINAL, self.ledger)):
            self.assertEqual(manager.validate(document), [])
            for path, content in manager.products(document).items():
                self.assertEqual(content.encode(), (folder / path).read_bytes(), path)
        for name, blob in manager.WARD_PINS.items():
            self.assertEqual(manager.git_blob((BEFORE / name).read_bytes()), blob)
        project = read(BEFORE / "project.json")["milestone_source"]
        self.assertEqual(project["commit"], "ab7a24086ad92913c5b1251085af1d4d8908db29")
        pins.verify(read(ROOT / "coordination/local_products_assessment_pin_1_9.json"),
                    project["commit"], project["assessment_path"], project["assessment_blob"],
                    (BEFORE / "assessment.json").read_bytes())

    def test_preserve_every_endpoint_and_remainder(self):
        for ledger in self.neutral, self.ledger:
            original = copy.deepcopy(ledger)
            by_id = nodes(original)
            for mid, pair in UNITS.items():
                parent = by_id[mid]
                self.assertEqual(parent.pop("credit_divisor"), 5)
                self.assertTrue(parent.pop("credit_conjunction"))
                a, b = parent.pop("credit_parts")
                self.assertEqual((a["id"], b["id"]), (mid + ".1", mid + ".2"))
                self.assertEqual((a["credit_units"], b["credit_units"]), pair)
                self.assertEqual(b["acceptance"], parent["acceptance"] + [b["scope_boundary"]])
                self.assertEqual(b["depends_on_parts"], [a["id"]])
            for key in ("milestones", "routes", "categories", "scoring", "assessment_updates", "unscored_guardrails"):
                self.assertEqual(original[key], self.old[key])
            self.assertEqual(original["evidence"][:len(self.old["evidence"])], self.old["evidence"])
            all_parts = atoms(ledger)
            self.assertEqual(len(all_parts), 97)
            self.assertTrue(all(w > 0 for p, w in all_parts.values()))
            self.assertEqual([sum(w for key, (_, w) in all_parts.items() if key.startswith(letter))
                              for letter in "ABCDEF"], [10, 10, 25, 20, 20, 15])

    def test_inherited_status_grade_and_availability_on_each_route(self):
        self.assertEqual(self.neutral["scoring_revision"]["proof_decisions"], [])
        self.assertEqual(self.neutral["evidence"], self.old["evidence"])
        neutral = atoms(self.neutral)
        for key, (node, weight) in atoms(self.old).items():
            if key not in UNITS:
                self.assertEqual(neutral[key], (node, weight))
                continue
            for route in self.routes:
                for suffix in (".1", ".2"):
                    child = neutral[key + suffix][0]["routes"][route]
                    self.assertNotIn("grade", child)
                    for field in ("status", "closure_evidence"):
                        self.assertEqual(child[field], node["routes"][route][field])
        result = manager.assess(self.neutral)
        for key in ("route_scores", "main_only_route_scores", "route_scores_rational",
                    "main_only_route_scores_rational", "route_credit_breakdown", "status_counts",
                    "cross_route_coverage", "main_only_cross_route_coverage", "main_only_headline_score",
                    "headline_score", "graded_status_reassessments", "main_publication", "assessment_updates"):
            self.assertEqual(result[key], self.before[key])
        for current, old in zip(result["categories"], self.before["categories"]):
            self.assertEqual(current["scores"], old["scores"])

    def test_complete_recount_and_exact_list_of_changes(self):
        baseline = atoms(self.neutral)
        evidence = index(self.ledger["evidence"])
        changed = {}
        for route in self.routes:
            score = main = complete = Fraction(0)
            subtotals = dict.fromkeys("ABCDEF", Fraction(0))
            for key, (part, w) in atoms(self.ledger).items():
                state = part["routes"][route]
                self.assertNotIn("grade", state)
                old = baseline[key][0]["routes"][route]
                grade = GRADES[state["status"]]
                score += w * grade
                subtotals[key[0]] += w * grade
                if grade == 1:
                    complete += w
                if all(evidence[r["source"]]["availability"] == "assessed_main" for r in state["closure_evidence"]):
                    main += w * grade
                if state["status"] != old["status"]:
                    self.assertEqual((old["status"], state["status"]), ("partial", "complete"))
                    changed[route, key] = w
                elif route in ACTIVE and key in {mid + ".2" for mid in UNITS}:
                    self.assertEqual(state, dict(old, next_action=state["next_action"]))
                else:
                    self.assertEqual(state, old)
            self.assertEqual(self.after["route_scores"][route], score)
            self.assertEqual(self.after["main_only_route_scores"][route], main)
            self.assertEqual(self.after["route_credit_breakdown"][route],
                             dict(completed_weight=complete, graded_incomplete_credit=score - complete))
            self.assertEqual(subtotals, {g["id"]: g["scores"][route] for g in self.after["categories"]})
            self.assertEqual(score - self.before["route_scores"][route], Fraction(7, 10) if route in ACTIVE else 0)
            self.assertEqual(complete - self.before["route_credit_breakdown"][route]["completed_weight"],
                             Fraction(7, 5) if route in ACTIVE else 0)
        self.assertEqual(changed, {(r, k + ".1"): Fraction(u, 5) for r in ACTIVE for k, (u, _) in UNITS.items()})
        self.assertEqual([self.after["route_scores"][r] for r in ACTIVE], [Fraction(359, 5), Fraction(721, 10)])
        self.assertEqual(self.after["explicit_grade_count"], 0)
        for key in ("headline_score", "cross_route_coverage", "main_only_headline_score", "main_only_cross_route_coverage"):
            self.assertEqual(self.after[key], Fraction(721, 10))

    def test_d03_credit_once_and_right_sibling(self):
        d03 = self.after["refined_milestones"]["D03"]
        sub = d03["nested_refinements"]["D03.2"]
        self.assertEqual(sub["unchanged_parent_weight_rational"], {"numerator": 8, "denominator": 5})
        self.assertEqual(set(d03["atomic_part_route_grades"]), {"D03.1", "D03.2.1", "D03.2.2"})
        self.assertEqual(d03["part_route_statuses"], self.before["refined_milestones"]["D03"]["part_route_statuses"])
        for route in ACTIVE:
            self.assertEqual(sub["route_credit"][route], 1)
            self.assertEqual(d03["route_credit"][route], Fraction(7, 5))
            decision = next(x for x in self.plan["decisions"] if x["route"] == route and x["atom"] == "D03.2.1")
            self.assertEqual(nodes(self.ledger)["D03.2.2"]["routes"][route]["next_action"], decision["next"])

    def test_reviewed_text_and_actual_evidence(self):
        rev = self.after["scoring_revision"]
        catalog = index(self.ledger["evidence"])
        criterion = " ".join((HERE / "ordered_ward_1_10.md").read_text().split())
        review = (HERE / "ordered_ward_scope_1_10.md").read_text()
        self.assertEqual(set(self.plan["criteria"]), set(UNITS))
        self.assertEqual(rev["criterion_reviewer"], "/root/map110_criterion")
        self.assertIn(rev["criterion_reviewer"], review)
        for key, spec in self.plan["criteria"].items():
            for clause in spec["acceptance"] + [spec["remaining_scope"]]:
                self.assertIn(clause, criterion)
        ids = {}
        for packet in self.plan["packets"].values():
            for key, item in packet["sources"].items():
                self.assertNotIn(key, ids)
                ids[key] = packet["commit"] + ":" + item["path"]
                ref = catalog[ids[key]]
                self.assertEqual(ref["blob_sha"], manager.git_blob((ROOT / ref["path"]).read_bytes()))
                self.assertEqual(ref["availability"], "assessed_main")
                self.assertEqual(ref["commit"], packet["commit"])
        self.assertEqual(rev["scope_review"], ids["ordered_ward_scope_1_10"])
        self.assertEqual(rev["criteria"], ids["ordered_ward_1_10"])
        self.assertEqual(len(rev["proof_decisions"]), 10)
        for item, accepted in zip(self.plan["decisions"], rev["proof_decisions"], strict=True):
            proof = self.plan["packets"][item["packet"]]["commit"]
            self.assertIn(proof, review)
            self.assertIn(item["reviewer"], review)
            parent, suffix = item["atom"].rsplit(".", 1)
            self.assertEqual(suffix, "1")
            self.assertEqual(accepted, dict(route=item["route"], atom=item["atom"], proof_commit=proof,
                             scope_review=rev["scope_review"], reviewer=item["reviewer"], prior_grade=Fraction(1, 2),
                             weight=Fraction(UNITS[parent][0], 5), grade=1))
            state = nodes(self.ledger)[item["atom"]]["routes"][item["route"]]
            refs = state["closure_evidence"]
            self.assertEqual([r["source"] for r in refs], [ids[k] for k in item["references"]] + [rev["scope_review"]])
            self.assertEqual(state["hypothesis_checks"], item["hypotheses"])
            self.assertEqual(state["excluded_claims"], [item["excluded"]])
            self.assertEqual(refs[-1]["sections"], item["scope_section"])
            self.assertTrue(any(catalog[r["source"]]["kind"] == "proof_note" and
                                catalog[r["source"]]["commit"] == proof for r in refs))
            for ref in refs[:-1]:
                if catalog[ref["source"]]["commit"] != proof:
                    self.assertEqual(item["packet"], "overlap")
                    self.assertEqual(ref["source"], ids["wilson_repeated_jets_dec23"])
                    self.assertIn("finite slot", ref["sections"])

    def test_reject_invalid_splits_before_replay(self):
        for mode in ("parent", "units", "remainder", "type"):
            plan = copy.deepcopy(self.plan)
            spec = plan["criteria"]["D03.2"]
            if mode == "parent":
                plan["criteria"]["D03"] = spec
            elif mode == "units":
                spec["first_units"] = 8
            elif mode == "remainder":
                spec["remaining_clauses"].pop(0)
            else:
                spec["first_units"] = True
            with self.subTest(mode=mode), self.assertRaises(ValueError):
                manager.split_physical(copy.deepcopy(self.old), plan)

    def test_reject_ledger_substitutions(self):
        for mode in ("lost", "double", "receipt", "grade", "evidence", "units", "parent", "duplicate", "remainder"):
            bad = copy.deepcopy(self.ledger)
            row = nodes(bad)
            rev = bad["scoring_revision"]
            if mode == "lost":
                row["D03.2.2"]["acceptance"].pop(0)
            elif mode == "double":
                row["D03.2"]["routes"][ACTIVE[0]]["status"] = "complete"
            elif mode == "receipt":
                rev["implementation_review"] = rev["prior_graded_revision"]["implementation_review"]
            elif mode == "grade":
                row["E15.2"]["routes"][ACTIVE[1]]["grade"] = Fraction(3, 4)
            elif mode == "evidence":
                row["E16.1"]["routes"][ACTIVE[1]]["closure_evidence"].pop()
            elif mode == "units":
                row["D03.2.1"]["credit_units"] = 4
                row["D03.2.2"]["credit_units"] = 4
            elif mode == "parent":
                row["E08"]["dependencies"].append("D01")
            elif mode == "duplicate":
                rev["proof_decisions"].append(rev["proof_decisions"][0])
            else:
                row["E14.2"]["routes"][NATIVE[1]]["status"] = "complete"
            with self.subTest(mode=mode):
                self.assertTrue(manager.validate(bad))

    def test_independent_coordination_rejects_miscounts(self):
        self.assertEqual(coord.validate_ordered_ward_assessment(self.after, self.routes), self.before)
        for mode in ("double", "fraction", "leaf", "prior", "native", "grade", "weight", "order", "coverage",
                     "unknown", "tree", "review", "proof", "alias", "main", "complete", "empty"):
            bad = copy.deepcopy(self.after)
            rev = bad["scoring_revision"]
            first = rev["proof_decisions"][0]
            d03 = bad["refined_milestones"]["D03"]
            if mode == "double":
                d03["route_credit"][ACTIVE[1]] += Fraction(1, 5)
            elif mode == "fraction":
                d03["nested_refinements"]["D03.2"]["unchanged_parent_weight_rational"]["numerator"] = 10
            elif mode == "leaf":
                d03["atomic_part_route_statuses"]["D03.2.2"][ACTIVE[0]] = "complete"
            elif mode == "prior":
                rev["prior_graded_revision"]["proof_decisions"].pop()
            elif mode == "native":
                first["route"] = NATIVE[0]
            elif mode == "grade":
                first["grade"] = True
            elif mode == "weight":
                first["weight"] = Fraction(1, 5)
            elif mode == "order":
                rev["proof_decisions"].reverse()
            elif mode == "coverage":
                bad["main_only_cross_route_coverage"] -= Fraction(1, 5)
            elif mode == "unknown":
                first["atom"] = "D03.1"
            elif mode == "tree":
                rev["previous_ledger_blob"] = self.plan["tree"]
            elif mode == "review":
                first["reviewer"] = "/root"
            elif mode == "proof":
                first["proof_commit"] = self.plan["main"]
            elif mode == "alias":
                rev["scope_review"] = rev["criteria"]
            elif mode == "main":
                bad["main_only_route_scores"][ACTIVE[0]] -= Fraction(1, 10)
            elif mode == "complete":
                bad["route_credit_breakdown"][ACTIVE[1]]["completed_weight"] += 1
            else:
                rev["proof_decisions"].pop()
            with self.subTest(mode=mode), self.assertRaises(coord.Invalid):
                coord.validate_ordered_ward_assessment(bad, self.routes)

    def test_receipt_and_published_membership(self):
        prior = self.old["scoring_revision"]["implementation_review"]
        record = manager.WARD_CODE_REVIEW
        if record:
            pins.verify_review(record, ward=True)
            source = read(FINAL / "project.json")["milestone_source"]
            proof = read(ROOT / "coordination/ordered_ward_assessment_pin_1_10.json")
            args = (source["commit"], source["assessment_path"], source["assessment_blob"], self.raw)
            pins.verify(proof, *args)
            for i in range(len(proof["trees"])):
                altered = copy.deepcopy(proof)
                altered["trees"][i] = altered["trees"][i][4:]
                with self.assertRaises(ValueError):
                    pins.verify(altered, *args)
        else:
            record = dict(prior, candidate=self.plan["main"], path=pins.WARD_REVIEW_PATH,
                          reviewer="/root/map110_implementation")
        with self.assertRaises(ValueError):
            pins.verify_review(prior, ward=True)
        with self.assertRaises(ValueError):
            pins.verify_review(prior, products=True, ward=True)
        for key, value in dict(path=prior["path"], reviewer="/root/unrelated", candidate="c"*40,
                               commit=self.plan["main"], blob_sha="a"*40).items():
            with self.subTest(key=key), patch.object(manager, "WARD_CODE_REVIEW", dict(record, **{key: value})):
                forged = manager.ordered_ward_ledger()
                self.assertTrue(manager.validate(forged))
                with self.assertRaises(coord.Invalid):
                    coord.validate_ordered_ward_assessment(manager.assess(forged), self.routes)

    def test_publication(self):
        # Preserve the historical publication test against its own canonical bytes.
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        root = Path(temporary.name)
        (root / "coordination").symlink_to(ROOT / "coordination", target_is_directory=True)
        folder = root / "n1/milestones"
        folder.mkdir(parents=True)
        for item in HERE.iterdir():
            original = (FINAL / item.name) if item.name == "assessment.json" else item
            (folder / item.name).symlink_to(original, target_is_directory=original.is_dir())
        historical = patch.object(coord, "ROOT", root)
        historical.start()
        self.addCleanup(historical.stop)
        project, tasks = read(FINAL / "project.json"), read(ROOT / "coordination/tasks.json")
        snapshot, raw = self.after, self.raw
        source = project["milestone_source"]
        if manager.WARD_CODE_REVIEW is None:
            self.assertEqual(self.after["assessment_state"], "proposed")
            self.assertEqual(snapshot, self.before)
            with self.assertRaises(coord.Invalid):
                coord.validate(project, snapshot, tasks, raw, published=True)
        else:
            self.assertEqual(self.after["assessment_state"], "reviewed")
            self.assertEqual(raw, self.raw)
            coord.validate(project, snapshot, tasks, raw, published=True)
            for key, value in [("commit", self.plan["main"]), ("proof_commit", source["commit"])]:
                changed = copy.deepcopy(project)
                changed["milestone_source"][key] = value
                with self.assertRaises(coord.Invalid):
                    coord.validate(changed, snapshot, tasks, raw, published=True)
        source.update(pending_pins=["commit", "pull_request"], commit=coord.PLACEHOLDER_COMMIT,
                      pull_request=0, assessment_blob=manager.git_blob(self.raw),
                      proof_commit=self.plan["main"], assessed_main=self.plan["main"])
        coord.validate(project, self.after, tasks, self.raw)
        report = coord.render(project, self.after, tasks)
        for snippet in ("ordered_ward_1_10.md", "ordered_ward_scope_1_10.md", "97 atomic gates",
                        "D03.2.1, E08.1, E14.1, E15.1, E16.1", "71.8/100", "72.1/100"):
            self.assertIn(snippet, report)
        with self.assertRaises(coord.Invalid):
            coord.validate(project, self.after, tasks, self.raw, published=True)
        altered = self.raw + b" "
        source["assessment_blob"] = manager.git_blob(altered)
        with self.assertRaises(coord.Invalid):
            coord.validate(project, self.after, tasks, altered)


if __name__ == "__main__":
    unittest.main(verbosity=2)
