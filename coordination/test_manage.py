"""Regression checks for coordination failures that could mislead collaborators."""

import copy
import importlib.util
import json
import tempfile
import unittest
from fractions import Fraction
from pathlib import Path


SPEC = importlib.util.spec_from_file_location("coordination_manage", Path(__file__).with_name("manage.py"))
manage = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(manage)
MILESTONE_SPEC = importlib.util.spec_from_file_location(
    "milestone_manage", Path(__file__).resolve().parents[1] / "n1/milestones/manage.py")
milestones = importlib.util.module_from_spec(MILESTONE_SPEC)
MILESTONE_SPEC.loader.exec_module(milestones)


class CoordinationFailures(unittest.TestCase):
    def setUp(self):
        self.assessment = {
            "map_version": "1.0.0", "assessment_date": "2026-11-24", "milestone_count": 1,
            "total_points": 100, "route_scores": {"wilson_majorana": 0},
            "main_only_route_scores": {"wilson_majorana": 0}, "categories": [{"id": "A", "count": 1}],
        }
        self.raw = (json.dumps(self.assessment) + "\n").encode("utf-8")
        self.project = {
            "schema_version": 1, "repository": "example/research", "snapshot_date": "2026-11-24",
            "observed_main": "1" * 40, "completion_target": "One coherent interacting theory.",
            "milestone_source": {
                "commit": "2" * 40, "branch": "research/map", "pull_request": 8,
                "assessment_path": "n1/milestones/assessment.json",
                "assessment_blob": manage.git_blob_sha(self.raw),
                "assessed_main": "3" * 40, "proof_commit": "4" * 40,
            },
            "routes": [{"id": "wilson_majorana", "title": "Wilson–Majorana", "scope": "Its own physical law"}],
            "pull_requests": [{"number": 8, "title": "Map", "head_ref": "research/map", "head_sha": "2" * 40,
                               "base_ref": "main", "role": "Pinned proof map"}],
        }
        self.tasks = {"schema_version": 1, "tasks": [{
            "id": "audit-input", "title": "Audit the pinned input", "milestone": None, "route": "coordination",
            "priority": 1, "entry_level": True, "summary": "Record the actual input scope.",
            "prerequisites": [], "deliverables": ["A scoped note."], "acceptance": ["Separate reviewer checks the pin."],
            "excluded_claims": ["No scientific completion credit."], "depends_on": [],
            "source_commit": "1" * 40, "sources": [{"path": "README.md", "ref": "1" * 40}],
            "file_scope": ["coordination/reviews/"], "issue_number": 9,
        }]}

    def validate(self, raw=None, published=True):
        manage.validate(self.project, self.assessment, self.tasks, self.raw if raw is None else raw, published=published)

    def test_assessment_must_match_exact_pinned_bytes(self):
        self.validate()
        with self.assertRaisesRegex(manage.Invalid, "pinned source Git blob"):
            self.validate(self.raw + b" ")

    def test_duplicate_tasks_cannot_split_ownership(self):
        self.tasks["tasks"].append(copy.deepcopy(self.tasks["tasks"][0]))
        with self.assertRaisesRegex(manage.Invalid, "duplicate task identifier"):
            self.validate()

    def test_duplicate_issue_links_cannot_merge_different_packets(self):
        other = copy.deepcopy(self.tasks["tasks"][0])
        other["id"] = "second-packet"
        self.tasks["tasks"].append(other)
        with self.assertRaisesRegex(manage.Invalid, "duplicate issue number"):
            self.validate()

    def test_unknown_route_rejected(self):
        self.tasks["tasks"][0]["route"] = "pooled_susy"
        with self.assertRaisesRegex(manage.Invalid, "unknown route"):
            self.validate()

    def test_coordination_task_cannot_claim_milestone(self):
        self.tasks["tasks"][0]["milestone"] = "A01"
        with self.assertRaisesRegex(manage.Invalid, "coordination tasks have no milestone"):
            self.validate()

    def test_dependency_cycle_and_missing_dependency_rejected(self):
        self.tasks["tasks"][0]["depends_on"] = ["audit-input"]
        with self.assertRaisesRegex(manage.Invalid, "dependency cycle"):
            self.validate()
        self.tasks["tasks"][0]["depends_on"] = ["unknown-packet"]
        with self.assertRaisesRegex(manage.Invalid, "unknown dependency"):
            self.validate()

    def test_unpublished_task_cannot_pass_release_check(self):
        self.tasks["tasks"][0]["issue_number"] = None
        self.validate(published=False)
        with self.assertRaisesRegex(manage.Invalid, "publish the GitHub issue"):
            self.validate()

    def test_repository_escape_rejected(self):
        self.tasks["tasks"][0]["file_scope"] = ["../another-project/"]
        with self.assertRaisesRegex(manage.Invalid, "repository-relative path"):
            self.validate()

    def test_pr_number_cannot_be_mistaken_for_task_issue(self):
        self.tasks["tasks"][0]["issue_number"] = 8
        with self.assertRaisesRegex(manage.Invalid, "collides with snapshotted PR"):
            self.validate()

    def test_generated_entry_cannot_hide_changed_task_spec(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "COORDINATION.md").write_text(manage.render(self.project, self.assessment, self.tasks), encoding="utf-8")
            manage.check_generated(root, self.project, self.assessment, self.tasks)
            self.tasks["tasks"][0]["title"] = "A materially different packet"
            with self.assertRaisesRegex(manage.Invalid, "stale"):
                manage.check_generated(root, self.project, self.assessment, self.tasks)


class PostRevisionAccounting(unittest.TestCase):
    """An unchanged-map 2/25 proof follows a historical 1/50 refinement proof."""

    def setUp(self):
        CoordinationFailures.setUp(self)
        route = "wilson_majorana"
        def rational(value):
            return {route: milestones.rational_record(value)}
        def update(pin, delta, atoms):
            return {
                "commit": pin * 40, "previous_assessment": "2" * 40,
                "change_type": "reviewed_proof" if delta else "reviewed_evidence",
                "summary": "Full historical prose is retained only in the ledger.",
                "route_point_deltas_rational": rational(delta),
                "accounting_only_point_deltas_rational": rational(0),
                "completed_route_atoms": [route + ":" + atom for atom in atoms],
                "previous_current_pr_evidence": {"pull_request": 8, "commit": "1" * 40},
            }
        history = [update("1", Fraction(403, 10), ["A01.1"]),
                   update("5", Fraction(1, 50), ["A01.2"])]
        history += [update(pin, 0, []) for pin in "6789b"]
        history.append(update("a", Fraction(2, 25), ["A01.3"]))
        revision = {
            "from_map_version": "1.2.0", "to_map_version": "1.3.0", "original_map_version": "1.0.0",
            "original_route_scores": {route: 40}, "original_assessment_path": "history/original.json",
            "previous_assessment_path": "history/previous.json", "accounting_change_reason": "Historical refinement.",
            "previous_route_scores_rational": rational(Fraction(403, 10)),
            "revised_accounting_baseline_rational": rational(Fraction(403, 10)),
            "no_new_proof_route_scores_rational": rational(Fraction(403, 10)),
            "new_mathematical_score_increment_rational": rational(Fraction(1, 50)),
            "accepted_proof_commit": "5" * 40, "review_status": "accepted",
        }
        def state(status):
            return {route: {"status": status, "closure_evidence": [{"source": "proof"}] if status == "complete" else []}}
        self.ledger = {
            "schema_version": 2, "map_version": "1.3.0", "assessment_date": "2026-11-28",
            "routes": [{"id": route}], "categories": [{"id": "A", "title": "Accounting fixture", "weight": 100}],
            "evidence": [{"id": "proof", "commit": "a" * 40, "availability": "open_pull_request"}]
                        + [{"id": pin, "commit": pin * 40, "availability": "open_pull_request"} for pin in "156789b"],
            "milestones": [{"id": "A01", "category": "A", "weight": 100, "credit_divisor": 50,
                            "routes": state("partial"), "credit_parts": [
                                {"id": "A01.1", "credit_units": 2015, "routes": state("complete")},
                                {"id": "A01.2", "credit_units": 1, "routes": state("complete")},
                                {"id": "A01.3", "credit_units": 4, "routes": state("complete")},
                                {"id": "A01.4", "credit_units": 2980, "routes": state("open")},
                            ]}],
            "scoring_revision": revision, "scoring_revision_history": [{"preserve": "unchanged"}],
            "assessment_updates": history,
        }
        self.assessment = milestones.assess(self.ledger)
        self.pin()

    def pin(self):
        self.raw = (milestones.exact_json(self.assessment) + "\n").encode("utf-8")
        self.project["milestone_source"]["assessment_blob"] = manage.git_blob_sha(self.raw)

    def validate(self):
        self.pin()
        manage.validate(self.project, self.assessment, self.tasks, self.raw, published=True)

    def test_generator_copies_only_unique_anchor_suffix_and_preserves_history(self):
        before = copy.deepcopy(self.ledger)
        result = milestones.assess(self.ledger)
        self.assertEqual(self.ledger, before)
        self.assertEqual(result["scoring_revision"], before["scoring_revision"])
        self.assertEqual(len(result["assessment_updates"]), 6)
        self.assertEqual([record["commit"] for record in result["assessment_updates"]],
                         [record["commit"] for record in before["assessment_updates"][2:]])
        self.assertTrue(all("summary" not in record for record in result["assessment_updates"]))
        result["assessment_updates"][0]["route_point_deltas_rational"]["wilson_majorana"]["numerator"] = 99
        self.assertEqual(self.ledger, before)

    def test_current_unchanged_map_proof_increment_is_accepted_and_rendered(self):
        self.validate()
        self.assertEqual(self.assessment["route_scores"]["wilson_majorana"], Fraction(202, 5))
        self.assertEqual(self.assessment["assessment_updates"][-1]["route_point_deltas_rational"]["wilson_majorana"],
                         {"numerator": 2, "denominator": 25})
        output = manage.render(self.project, self.assessment, self.tasks)
        self.assertIn("Historical mathematical increase accepted with this refinement: Wilson–Majorana 0.02", output)
        self.assertIn("Post-revision mathematical increase: Wilson–Majorana 0.08", output)
        self.assertIn("40.4/100", output)

    def test_missing_or_mismatched_proof_delta_cannot_explain_current_score(self):
        valid = copy.deepcopy(self.assessment)
        for mode in ("missing", "mismatched", "omitted_metadata"):
            with self.subTest(mode=mode):
                self.assessment = copy.deepcopy(valid)
                if mode == "missing":
                    self.assessment["assessment_updates"].pop()
                elif mode == "mismatched":
                    self.assessment["assessment_updates"][-1]["route_point_deltas_rational"]["wilson_majorana"]["numerator"] = 1
                else:
                    del self.assessment["assessment_updates"]
                with self.assertRaisesRegex(manage.Invalid, "increments disagrees"):
                    self.validate()

    def test_anchor_replay_duplicate_commit_and_duplicate_atom_are_rejected(self):
        valid = copy.deepcopy(self.assessment)
        for mode in ("anchor", "commit", "atom"):
            with self.subTest(mode=mode):
                self.assessment = copy.deepcopy(valid)
                if mode == "anchor":
                    self.assessment["assessment_updates"].append(copy.deepcopy(self.ledger["assessment_updates"][1]))
                else:
                    duplicate = copy.deepcopy(self.assessment["assessment_updates"][-1])
                    if mode == "atom":
                        duplicate["commit"] = "f" * 40
                    self.assessment["assessment_updates"].append(duplicate)
                with self.assertRaisesRegex(manage.Invalid, "duplicate|already counted"):
                    self.validate()

    def test_nonzero_accounting_unknown_routes_and_inexact_numbers_are_rejected(self):
        valid = copy.deepcopy(self.assessment)
        for mode in ("accounting", "route", "float", "boolean", "denominator"):
            with self.subTest(mode=mode):
                self.assessment = copy.deepcopy(valid)
                update = self.assessment["assessment_updates"][-1]
                if mode == "accounting":
                    update["accounting_only_point_deltas_rational"]["wilson_majorana"]["numerator"] = 1
                elif mode == "route":
                    update["route_point_deltas_rational"]["invented_route"] = {"numerator": 0, "denominator": 1}
                else:
                    field = "denominator" if mode == "denominator" else "numerator"
                    update["route_point_deltas_rational"]["wilson_majorana"][field] = {
                        "float": 2.0, "boolean": True, "denominator": 0}[mode]
                with self.assertRaises((manage.Invalid, TypeError)):
                    self.validate()

    def test_each_update_needs_valid_commit_and_provenance(self):
        valid = copy.deepcopy(self.assessment)
        for field in ("commit", "previous_assessment", "change_type", "previous_current_pr_evidence"):
            with self.subTest(field=field):
                self.assessment = copy.deepcopy(valid)
                self.assessment["assessment_updates"][0][field] = ""
                with self.assertRaises(manage.Invalid):
                    self.validate()

    def test_generator_rejects_missing_or_ambiguous_anchor_and_old_atom_replay(self):
        valid = copy.deepcopy(self.ledger)
        for mode in ("missing", "duplicate", "old_atom", "legacy_atom", "ambiguous_atom", "weight"):
            with self.subTest(mode=mode):
                self.ledger = copy.deepcopy(valid)
                if mode == "missing":
                    self.ledger["scoring_revision"]["accepted_proof_commit"] = "f" * 40
                elif mode == "duplicate":
                    self.ledger["assessment_updates"].append(copy.deepcopy(self.ledger["assessment_updates"][1]))
                elif mode == "old_atom":
                    self.ledger["assessment_updates"][-1]["completed_route_atoms"] = ["wilson_majorana:A01.2"]
                elif mode == "legacy_atom":
                    self.ledger["assessment_updates"][0]["completed_route_atoms"] = ["A01.1/wilson_majorana"]
                    self.ledger["assessment_updates"][-1]["completed_route_atoms"] = ["wilson_majorana:A01.1"]
                    self.ledger["assessment_updates"][-1]["route_point_deltas_rational"]["wilson_majorana"] = {
                        "numerator": 403, "denominator": 10}
                elif mode == "ambiguous_atom":
                    self.ledger["assessment_updates"][0]["completed_route_atoms"] = ["wilson_majorana:A01.1/wilson_majorana"]
                else:
                    self.ledger["assessment_updates"][-1]["route_point_deltas_rational"]["wilson_majorana"]["numerator"] = 1
                with self.assertRaises(ValueError):
                    milestones.assess(self.ledger)

    def test_legacy_schema_two_retains_historical_equality_without_update_metadata(self):
        self.ledger["milestones"][0]["credit_parts"][2]["routes"]["wilson_majorana"] = {
            "status": "partial", "closure_evidence": []}
        self.ledger["assessment_updates"] = self.ledger["assessment_updates"][:2]
        self.assessment = milestones.assess(self.ledger)
        del self.assessment["assessment_updates"]
        self.validate()
        self.assertEqual(self.assessment["route_scores"]["wilson_majorana"], Fraction(1008, 25))
        del self.ledger["scoring_revision"]["accepted_proof_commit"]
        self.assertNotIn("assessment_updates", milestones.assess(self.ledger))


if __name__ == "__main__":
    unittest.main()
