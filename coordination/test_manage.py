"""Regression checks for coordination failures that could mislead collaborators."""

import copy
import importlib.util
import json
import tempfile
import unittest
from pathlib import Path


SPEC = importlib.util.spec_from_file_location("coordination_manage", Path(__file__).with_name("manage.py"))
manage = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(manage)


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


if __name__ == "__main__":
    unittest.main()
