"""Exact and adversarial regressions for the authorized incremental grade stage.

The normal CI path requires the real reviewed publication. The explicit
--candidate switch exists solely for pre-review local testing. All mutations
take place in an isolated fixture, never in the repository being reviewed.
"""
from __future__ import annotations

from contextlib import contextmanager
import copy
from fractions import Fraction as F
import importlib.util
import json
from pathlib import Path
import runpy
import shutil
import sys
import tempfile
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
# Independent publication-stage authorization. Keep this small stage table
# distinct from the proposal being tested; an edited proposal cannot select
# its own approved atom/weight set or expected score. Historical versions keep
# their exact old tests in their pinned archive.
APPROVED_STAGES = {
    "1.15.0": {
        "predecessor": "1.14.0",
        "prior_ledger_blob": "6293dd4584f7315c489bdeee0f7e748816e09d97",
        "prior_assessment_blob": "c3e7f80902b5248fe30d30ca3159b1598a053604",
        "prior_test_blob": "03f01c3a2fec529dda8a305bea0f0e10a83f4a33",
        "prior_workflow_blob": "be9bbbcbb9d52ce269ed1daf48d282a0f0e56d52",
        "decisions": {("E12.2", "adjoint_overlap"): F(8, 5),
                      ("E16.2", "adjoint_overlap"): F(4, 5)},
        "held": {"D06.2", "E13.2", "E14.2", "E15.2"},
        "prior_grades": {("E14.2", "adjoint_overlap"): F(3, 4)},
        "prior_score": F("81.45"),
        "score": F("82.05"),
        "completed": F("59.40"),
        "explicit_grades": 9,
    },
    "1.16.0": {
        "predecessor": "1.15.0",
        "prior_ledger_blob": "c7ecfd9afaa3749409a5cfd63320bac600d12b99",
        "prior_assessment_blob": "62df68dc83e09626ddfe272ce9e34c88518d7bf3",
        "prior_test_blob": "9d014ec9d2b62b1cda64a529af32aa049ffbbbb4",
        "prior_workflow_blob": "be9bbbcbb9d52ce269ed1daf48d282a0f0e56d52",
        "decisions": {("D08", "adjoint_overlap"): F(2),
                      ("D12", "adjoint_overlap"): F(1),
                      ("F04", "adjoint_overlap"): F(1),
                      ("F08", "adjoint_overlap"): F(2),
                      ("F09", "adjoint_overlap"): F(2),
                      ("F10", "adjoint_overlap"): F(2)},
        "held": {"F05", "F02", "E14.2"},
        "prior_grades": {("E14.2", "adjoint_overlap"): F(3, 4)},
        "prior_score": F("82.05"),
        "score": F("84.55"),
        "completed": F("59.40"),
        "explicit_grades": 15,
    },
    "1.17.0": {
        "predecessor": "1.16.0",
        "prior_ledger_blob": "11c933224bc82042099418265d5f17d857d57f10",
        "prior_assessment_blob": "5218ad8371ebbc12aca5bcf3440263c02025b0b6",
        "prior_test_blob": "e4858c7b201fdc6604ae1a77587e663da18e2e05",
        "prior_workflow_blob": "be9bbbcbb9d52ce269ed1daf48d282a0f0e56d52",
        "decisions": {("D06.2", "adjoint_overlap"): F(4, 5),
                      ("F07", "adjoint_overlap"): F(1)},
        "held": {"D08", "F02", "F05", "E14.2"},
        "prior_grades": {("D08", "adjoint_overlap"): F(3, 4),
                         ("E14.2", "adjoint_overlap"): F(3, 4)},
        "prior_score": F("84.55"),
        "score": F("85.00"),
        "completed": F("59.40"),
        "explicit_grades": 17,
    },
    "1.18.0": {
        "predecessor": "1.17.0",
        "prior_ledger_blob": "c4e4c675356ec0a8ac66b9753cc2eb45c24a7894",
        "prior_assessment_blob": "52227b7fc269a0e10e374a08cd268fbb7b9d218f",
        "prior_test_blob": "99b00dae6513dccde480028a15e3d1e2e8346e08",
        "prior_workflow_blob": "be9bbbcbb9d52ce269ed1daf48d282a0f0e56d52",
        "decisions": {("D09", "adjoint_overlap"): F(2),
                      ("F03", "adjoint_overlap"): F(1),
                      ("F05", "adjoint_overlap"): F(2),
                      ("F06", "adjoint_overlap"): F(1)},
        "held": {"F02", "D08", "E14.2", "F10"},
        "prior_grades": {("D08", "adjoint_overlap"): F(3, 4),
                         ("E14.2", "adjoint_overlap"): F(3, 4),
                         ("F10", "adjoint_overlap"): F(3, 4)},
        "prior_score": F("85.00"),
        "score": F("86.50"),
        "completed": F("59.40"),
        "explicit_grades": 21,
    },
    "1.19.0": {
        "predecessor": "1.18.0",
        "prior_ledger_blob": "08b07de4a15a97231bce2f724219597b2faec849",
        "prior_assessment_blob": "cf6025cfa9d5dc6830537f111e74f2404b34fc08",
        "prior_test_blob": "8bfb15dc8123b03ce373b24c02a2c32e784104c7",
        "prior_workflow_blob": "be9bbbcbb9d52ce269ed1daf48d282a0f0e56d52",
        "decisions": {("F02", "adjoint_overlap"): F(2)},
        "held": {"D08", "D09", "D11", "D12", "F03", "F05", "F06", "F08", "F10"},
        "prior_grades": {("D08", "adjoint_overlap"): F(3, 4),
                         ("D09", "adjoint_overlap"): F(3, 4),
                         ("D12", "adjoint_overlap"): F(3, 4),
                         ("F03", "adjoint_overlap"): F(3, 4),
                         ("F05", "adjoint_overlap"): F(3, 4),
                         ("F06", "adjoint_overlap"): F(3, 4),
                         ("F08", "adjoint_overlap"): F(3, 4),
                         ("F10", "adjoint_overlap"): F(3, 4)},
        "prior_score": F("86.50"),
        "score": F("87.00"),
        "completed": F("59.40"),
        "explicit_grades": 22,
    },
    "1.20.0": {
        "predecessor": "1.19.0",
        "prior_ledger_blob": "6e9ff5dd26a59322efdf35b0c972bca5fb08ff75",
        "prior_assessment_blob": "520d5ac1df134026eddd19f3295979ec93ca3613",
        "prior_test_blob": "c05a62b9cca66f56e1b5d431a07cc63c4972d9a8",
        "prior_workflow_blob": "be9bbbcbb9d52ce269ed1daf48d282a0f0e56d52",
        "decisions": {("F02", "adjoint_overlap"): F(2)},
        "held": {"D08", "D09", "D10.2", "D11", "D12", "F01", "F03", "F04", "F05", "F06", "F08", "F10"},
        "prior_grades": {("D08", "adjoint_overlap"): F(3, 4),
                         ("D09", "adjoint_overlap"): F(3, 4),
                         ("D10.2", "adjoint_overlap"): F(3, 4),
                         ("D12", "adjoint_overlap"): F(3, 4),
                         ("F01", "adjoint_overlap"): F(3, 4),
                         ("F04", "adjoint_overlap"): F(3, 4),
                         ("F03", "adjoint_overlap"): F(3, 4),
                         ("F05", "adjoint_overlap"): F(3, 4),
                         ("F06", "adjoint_overlap"): F(3, 4),
                         ("F08", "adjoint_overlap"): F(3, 4),
                         ("F10", "adjoint_overlap"): F(3, 4)},
        "prior_score": F("87.00"),
        "score": F("87.50"),
        "completed": F("61.40"),
        "explicit_grades": 21,
    },
}
CANDIDATE = "--candidate" in sys.argv
if CANDIDATE:
    sys.argv.remove("--candidate")
if "--version" in sys.argv:
    i = sys.argv.index("--version")
    VERSION = sys.argv[i + 1]
    del sys.argv[i:i + 2]
else:
    # Before review the live ledger may still be the frozen predecessor. CI
    # without --candidate must dispatch from the actual reviewed live ledger.
    VERSION = (max(APPROVED_STAGES, key=lambda v: tuple(map(int, v.split("."))))
               if CANDIDATE else json.loads((HERE / "ledger.json").read_bytes())["map_version"])
assert VERSION in APPROVED_STAGES, "unauthorized incremental regression stage"
APPROVED = APPROVED_STAGES[VERSION]
COMPLETION = VERSION == "1.20.0"
PREDECESSOR = APPROVED["predecessor"]
ROUTE = "adjoint_overlap"
ATOM = next(atom for atom, route in APPROVED["decisions"] if route == ROUTE)
# The held-atom mutation must actually change a default-half grade;
# a previously reviewed 3/4 hold would make that test a no-op.
HELD_ATOM = next(atom for atom in sorted(APPROVED["held"])
                 if (atom, ROUTE) not in APPROVED["prior_grades"])
DELTA = sum((w / 4 for w in APPROVED["decisions"].values()), F(0))
STEM = "map_" + VERSION.replace(".", "_")
PRIOR_STEM = "map_" + PREDECESSOR.replace(".", "_")
PLAN = "n1/milestones/grade_transitions/" + STEM + ".json"
SOURCES = "n1/milestones/grade_transitions/" + STEM + "_sources.json"
RECEIPT = "n1/milestones/grade_transitions/" + STEM + "_receipt.json"
REVIEW_PIN = "n1/milestones/grade_transitions/" + STEM + "_implementation_pin.json"

def read(path):
    return json.loads(path.read_bytes(), parse_float=F)


def load(name, file):
    spec = importlib.util.spec_from_file_location(name, file)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


manager = load("incremental_milestones", HERE / "manage.py")
coord = load("incremental_independent_coordination", ROOT / "coordination/manage.py")
engine = runpy.run_path(str(HERE / "grade_transition.py"))
pin_api = runpy.run_path(str(HERE / "grade_transition_pin.py"))
history = runpy.run_path(str(HERE / "replay_grade_history.py"))


def leaf_records(ledger):
    return {node["id"]: (node, weight) for item in ledger["milestones"]
            for node, weight in manager.atomic_entries(item)}


def link_with_copies(src: Path, dst: Path, copy_paths):
    """Mount read-only source inputs except the small files to be tampered."""
    dst.mkdir(parents=True, exist_ok=True)
    grouped = {}
    for path in copy_paths:
        parts = tuple(path.parts)
        grouped.setdefault(parts[0], []).append(Path(*parts[1:]))
    for entry in src.iterdir():
        target = dst / entry.name
        if entry.name not in grouped:
            target.symlink_to(entry, target_is_directory=entry.is_dir())
        elif entry.is_dir():
            link_with_copies(entry, target, grouped[entry.name])
        else:
            shutil.copy2(entry, target)


@contextmanager
def altered(path, replacement):
    old = path.read_bytes()
    assert not path.is_symlink()
    path.write_bytes(replacement)
    try:
        yield
    finally:
        path.write_bytes(old)


@contextmanager
def absent(path):
    assert not path.is_symlink()
    if not path.exists():
        yield
        return
    replacement = path.with_name(path.name + ".fixture-removed")
    path.rename(replacement)
    try:
        yield
    finally:
        replacement.rename(path)


class IncrementalGradeTransition(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.plan = engine["plan"](vars(manager), VERSION)
        cls.before = engine["baseline"](vars(manager), "ledger.json", VERSION)
        cls.before_assessment = engine["baseline"](vars(manager), "assessment.json", VERSION)
        cls.pending = engine["replay"](vars(manager), VERSION, candidate=True)
        cls.pending_assessment = manager.assess(cls.pending)

        cls.temporary = tempfile.TemporaryDirectory(prefix="grade-transition-tests-")
        cls.addClassCleanup(cls.temporary.cleanup)
        cls.fixture = Path(cls.temporary.name)
        shutil.copytree(HERE, cls.fixture / "n1/milestones")
        shutil.copytree(ROOT / "coordination", cls.fixture / "coordination")
        shutil.copytree(ROOT / ".github", cls.fixture / ".github")
        shutil.copy2(ROOT / "COORDINATION.md", cls.fixture / "COORDINATION.md")
        for item in ROOT.iterdir():
            if item.name not in {".git", ".github", "n1", "coordination", "COORDINATION.md"}:
                (cls.fixture / item.name).symlink_to(item, target_is_directory=item.is_dir())
        for item in (ROOT / "n1").iterdir():
            if item.name not in {"research", "milestones"}:
                (cls.fixture / "n1" / item.name).symlink_to(item, target_is_directory=item.is_dir())
        # The stage provenance verifier requires actual regular byte-exact files
        # for the newly reviewed sources (rather than symlinks).
        copy_sources = [Path(s["path"]).relative_to("n1/research")
                        for s in cls.plan["sources"].values()]
        link_with_copies(ROOT / "n1/research", cls.fixture / "n1/research", copy_sources)

        old_project = engine["baseline"](vars(manager), "project.json", VERSION)
        assessment_bytes = (manager.exact_json(cls.pending_assessment) + "\n").encode()
        cls.pending_project = copy.deepcopy(old_project)
        main = cls.plan["source_main"]["commit"]
        cls.pending_project.update(observed_main=main, snapshot_date=cls.plan["date"])
        cls.pending_project["milestone_source"] = dict(
            commit="0" * 40, branch="dot/map-" + VERSION.rsplit(".", 1)[0].replace(".", "-") + "-grade-transition", pull_request=0,
            assessment_path="n1/milestones/assessment.json",
            assessment_blob=manager.git_blob(assessment_bytes), assessed_main=main,
            proof_commit=main, pending_pins=["commit", "pull_request"],
        )

    @contextmanager
    def fixture_modules(self, *, pending=False):
        with patch.object(manager, "HERE", self.fixture / "n1/milestones"), \
                patch.object(coord, "ROOT", self.fixture):
            if pending:
                # These copies are read by the independent coordinator.
                ledger_path = self.fixture / "n1/milestones/ledger.json"
                data = (manager.exact_json(self.pending) + "\n").encode()
                with altered(ledger_path, data):
                    yield
            else:
                yield

    @contextmanager
    def changed_plan(self, edit):
        plan = copy.deepcopy(self.plan)
        edit(plan)
        with altered(self.fixture / PLAN, (json.dumps(plan, ensure_ascii=False, indent=2) + "\n").encode()):
            yield plan

    def test_archived_inputs_and_workflow_exact(self):
        _, frozen = history["verified_archive"](ROOT, self.plan)
        self.assertEqual(history["archived_suite"](frozen, PREDECESSOR),
                         history["HISTORICAL_113"] if PREDECESSOR == "1.13.0"
                         else history["SUCCESSOR_SUITE"])
        self.assertEqual(len(history["HISTORICAL_113"]), 11)
        self.assertEqual(len(history["SUCCESSOR_SUITE"]), 4)
        self.assertEqual(len(frozen), len(self.plan["archive"]))
        self.assertEqual(manager.git_blob(frozen["n1/milestones/ledger.json"].read_bytes()),
                         APPROVED["prior_ledger_blob"])
        self.assertEqual(manager.git_blob(frozen["n1/milestones/assessment.json"].read_bytes()),
                         APPROVED["prior_assessment_blob"])
        self.assertEqual(manager.git_blob(frozen["n1/milestones/test_grade_transition.py"].read_bytes()),
                         APPROVED["prior_test_blob"])
        self.assertEqual(manager.git_blob(frozen[".github/workflows/coordination.yml"].read_bytes()),
                         APPROVED["prior_workflow_blob"])
        # The historical runner must recurse into the prior exact workflow,
        # whose own first step replays Map 1.13 with actual Git provenance.
        self.assertEqual(history["archived_suite"](frozen, PREDECESSOR)[0],
                         ("n1/milestones/replay_grade_history.py", "--require-git", "--jobs", "2"))
        # Fail closed on an archive descriptor that omits the old reviewed program.
        bad = copy.deepcopy(self.plan)
        del bad["archive"]["n1/milestones/manage.py"]
        with self.assertRaises(ValueError):
            history["verified_archive"](ROOT, bad)

    def test_exact_authorized_recount_and_criteria(self):
        self.assertEqual(self.plan["version"], VERSION)
        self.assertEqual(self.plan["predecessor"], PREDECESSOR)
        rows = {(row["atom"], row["route"]): row for row in self.plan["decisions"]}
        self.assertEqual(len(rows), len(self.plan["decisions"]))
        self.assertEqual({k: F(row["weight"]) for k, row in rows.items()},
                         APPROVED["decisions"])
        self.assertEqual(set(self.plan["refused"]), APPROVED["held"])
        after = self.pending_assessment
        self.assertEqual(after["assessment_state"], "proposed")
        self.assertEqual(self.before_assessment["route_scores"][ROUTE], APPROVED["prior_score"])
        self.assertEqual(after["route_scores"][ROUTE], APPROVED["score"])
        self.assertEqual(after["main_only_route_scores"][ROUTE], APPROVED["score"])
        self.assertEqual(after["route_credit_breakdown"][ROUTE]["completed_weight"],
                         APPROVED["completed"])
        self.assertEqual(after["explicit_grade_count"], APPROVED["explicit_grades"])
        self.assertEqual(after["route_scores"][ROUTE] - self.before_assessment["route_scores"][ROUTE],
                         DELTA)
        self.assertEqual(after["atomic_gate_count"], 103)
        self.assertEqual(after["total_points"], 100)
        for key in ("status_counts", "atomic_status_counts"):
            expected = copy.deepcopy(self.before_assessment[key])
            if COMPLETION:
                expected[ROUTE]["partial"] -= 1
                expected[ROUTE]["complete"] += 1
            self.assertEqual(after[key], expected)
        if COMPLETION:
            self.assertEqual(after["grade_counts"][ROUTE],
                             {"0": 0, "1": 74, "3/4": 21, "1/2": 8, "1/4": 0})
        for route in after["route_scores"]:
            if route != ROUTE:
                self.assertEqual(after["route_scores"][route], self.before_assessment["route_scores"][route])
                self.assertEqual(after["main_only_route_scores"][route],
                                 self.before_assessment["main_only_route_scores"][route])
            self.assertEqual(after["route_credit_breakdown"][route]["completed_weight"],
                             self.before_assessment["route_credit_breakdown"][route]["completed_weight"]
                             + (F(2) if COMPLETION and route == ROUTE else F(0)))
        previous = leaf_records(self.before)
        current = leaf_records(self.pending)
        self.assertEqual(set(previous), set(current))
        self.assertEqual(sum((weight for _, weight in current.values()), F(0)), 100)
        for atom, (node, weight) in current.items():
            old_node, old_weight = previous[atom]
            self.assertEqual(weight, old_weight)
            self.assertEqual({k: v for k, v in node.items() if k != "routes"},
                             {k: v for k, v in old_node.items() if k != "routes"})
            for route, state in node["routes"].items():
                prior = old_node["routes"][route]
                if (atom, route) in APPROVED["decisions"]:
                    self.assertEqual(manager.grade_of(prior), F(3, 4) if COMPLETION else F(1, 2))
                    self.assertEqual(manager.grade_of(state), F(1) if COMPLETION else F(3, 4))
                    self.assertEqual(prior["status"], "partial")
                    self.assertEqual(state["status"], "complete" if COMPLETION else prior["status"])
                    self.assertEqual(state["closure_evidence"][:len(prior["closure_evidence"])],
                                     prior["closure_evidence"])
                    row = rows[(atom, route)]
                    names = [*row["proofs"], row["review"]]
                    prior_ids = {item["source"] for item in prior["closure_evidence"]}
                    expected_added = []
                    for name in names:
                        source_id = self.plan["sources"][name]["id"]
                        if source_id not in prior_ids:
                            expected_added.append(source_id)
                            prior_ids.add(source_id)
                    self.assertEqual([item["source"] for item in state["closure_evidence"]
                                      [len(prior["closure_evidence"]):]], expected_added)
                    if COMPLETION:
                        for key in (*manager.GRADE_FIELDS, "partial_status_review"):
                            self.assertNotIn(key, state)
                        self.assertEqual(state["closure_note"], row["grade_basis"])
                        self.assertEqual(state["completion_status_review"], self.plan["sources"][row["review"]]["id"])
                        self.assertEqual(state["remaining_condition"], "")
                        for key in ("hypothesis_checks", "excluded_claims", "next_action"):
                            self.assertEqual(state[key], row[key])
                        self.assertTrue(expected_added)
                    else:
                        self.assertEqual(state["grade_basis"], row["grade_basis"])
                        self.assertEqual(state["grade_review"]["reviewer"], row["reviewer"])
                else:
                    self.assertEqual(state, prior, (atom, route))
        for (atom, route), grade in APPROVED["prior_grades"].items():
            self.assertEqual(manager.grade_of(previous[atom][0]["routes"][route]), grade)
            self.assertEqual(current[atom][0]["routes"][route],
                             previous[atom][0]["routes"][route])
        self.assertEqual(self.pending["evidence"][:len(self.before["evidence"])], self.before["evidence"])
        audit = after["physical_supplier_audit"]
        self.assertEqual(audit["scope_grade_score_increment_rational"][ROUTE],
                         {"numerator": 0, "denominator": 1} if COMPLETION else
                         {"numerator": DELTA.numerator, "denominator": DELTA.denominator})
        self.assertEqual(audit["new_mathematical_score_increment_rational"][ROUTE],
                         {"numerator": DELTA.numerator, "denominator": DELTA.denominator} if COMPLETION else
                         {"numerator": 0, "denominator": 1})
        self.assertEqual(engine["validate"](vars(manager), self.pending, candidate=True), [])

    def test_candidate_is_not_a_publication(self):
        with self.fixture_modules(), absent(self.fixture / RECEIPT):
            # Candidate mode remains a deterministic local tool without receipt.
            pending = engine["replay"](vars(manager), VERSION, candidate=True)
            self.assertEqual(manager.exact_json(pending), manager.exact_json(self.pending))
            with self.assertRaises((OSError, ValueError)):
                engine["replay"](vars(manager), VERSION)
            with self.assertRaises(ValueError):
                engine["replay"](vars(manager), VERSION, candidate=False, receipt=False)
            self.assertTrue(engine["validate"](vars(manager), pending, candidate=False))
            self.assertTrue(manager.validate(pending))
        # A normal final published ledger must not silently validate as a local candidate.
        # The local candidate test path intentionally exercises missing receipt only.
        if not CANDIDATE:
            live = read(HERE / "ledger.json")
            self.assertTrue(engine["validate"](vars(manager), live, candidate=True))

    def test_malformed_decisions_rejected(self):
        def change_atom(p):
            p["decisions"][0]["atom"] = HELD_ATOM
        def duplicate(p):
            p["decisions"].append(copy.deepcopy(p["decisions"][0]))
        def set_row(field, value):
            return lambda p: p["decisions"][0].__setitem__(field, value)
        mutations = [
            ("held atom", change_atom),
            ("duplicate decision", duplicate),
            ("altered weight", set_row("weight", str(F(self.plan["decisions"][0]["weight"]) + F(1, 5)))),
            ("wrong status", set_row("status", "partial" if COMPLETION else "complete")),
            ("wrong grade", set_row("grade", "3/4" if COMPLETION else "1")),
            ("wrong prior grade", set_row("prior_grade", "1/4")),
            ("native historical route", set_row("route", "native_original")),
            ("same provider alias", set_row("reviewer_family", "Claude Opus 6")),
            ("reviewer-name family mislabel", set_row("reviewer", "Anthropic Claude Opus 5.6 /root/forged_reviewer")),
            ("no proof references", set_row("proofs", [])),
            ("wrong proof section", set_row("proof_sections", {})),
            ("missing scope receipt", set_row("review_receipt", {})),
            ("refusal overlap", lambda p: p["refused"].append(p["decisions"][0]["atom"])),
        ]
        if COMPLETION:
            mutations.extend([
                ("wrong existing route", set_row("route", "wilson_majorana")),
                ("wrong prior half", set_row("prior_grade", "1/2")),
                ("empty completion hypotheses", set_row("hypothesis_checks", [])),
                ("empty completion exclusions", set_row("excluded_claims", [])),
                ("empty completion next action", set_row("next_action", "")),
            ])
        with self.fixture_modules():
            self.assertEqual(engine["validate"](vars(manager), self.pending, candidate=True), [])
            for name, mutation in mutations:
                with self.subTest(name=name), self.changed_plan(mutation):
                    with self.assertRaises((KeyError, ValueError, TypeError)):
                        engine["replay"](vars(manager), VERSION, candidate=True)
            # The separate declared provider is not proof that the actual
            # named reviewer came from that provider. Check the precise guard,
            # rather than accepting rejection from a downstream checksum.
            with self.changed_plan(set_row("reviewer", "Anthropic Claude Opus 5.6 /root/forged_reviewer")):
                with self.assertRaisesRegex(ValueError, "cross-family"):
                    engine["replay"](vars(manager), VERSION, candidate=True)

    def test_source_and_frozen_artifact_substitution(self):
        with self.fixture_modules():
            self.assertEqual(engine["validate"](vars(manager), self.pending, candidate=True), [])
            for source in self.plan["sources"].values():
                file = self.fixture / source["path"]
                with self.subTest(path=source["path"]), altered(file, file.read_bytes() + b"\n"):
                    with self.assertRaises(ValueError):
                        pin_api["verify_sources"](self.plan, root=self.fixture)
            archive = self.fixture / "n1/milestones/history" / PRIOR_STEM
            file = archive / "assessment.json"
            with altered(file, file.read_bytes() + b"\n"):
                with self.assertRaises(ValueError):
                    pin_api["verify_sources"](self.plan, root=self.fixture)
            source_pin = self.fixture / SOURCES
            corrupt = read(source_pin)
            corrupt["ancestry"] = []
            with altered(source_pin, json.dumps(corrupt).encode()):
                with self.assertRaises(ValueError):
                    pin_api["verify_sources"](self.plan, root=self.fixture)

            # A real reachable ancestor is not enough: relabel the new scope
            # receipt to the earlier scientific proof commit, keeping the
            # actual proof origin tree and all main source bytes unchanged.
            # That authentic earlier tree does not contain the later scope note.
            original_pin = read(source_pin)
            proof = next(src for src in self.plan["sources"].values()
                         if src["kind"] == "proof_note")
            scope_name, scope = next((name, src) for name, src in self.plan["sources"].items()
                                     if src["kind"] == "scope_review")
            self.assertNotEqual(proof["commit"], scope["commit"])
            self.assertIn(proof["commit"], original_pin["origins"])
            self.assertIn(scope["commit"], original_pin["origins"])
            relabelled_pin = copy.deepcopy(original_pin)
            if not any(src["commit"] == scope["commit"] and name != scope_name
                       for name, src in self.plan["sources"].items()):
                del relabelled_pin["origins"][scope["commit"]]

            def relabel_ancestor(descriptor):
                record = descriptor["sources"][scope_name]
                record["commit"] = proof["commit"]
                record["id"] = proof["commit"] + ":" + record["path"]
                record["url"] = record["url"].replace(scope["commit"], proof["commit"])
                for decision in descriptor["decisions"]:
                    if decision["review"] == scope_name:
                        decision["review_receipt"]["commit"] = proof["commit"]

            with self.changed_plan(relabel_ancestor) as relabelled, \
                    altered(source_pin, json.dumps(relabelled_pin).encode()):
                with self.assertRaises((ValueError, KeyError)):
                    pin_api["verify_sources"](relabelled, root=self.fixture)

    def test_unreviewed_ledger_changes_rejected(self):
        mutations = (
            ("changed completion", lambda d: leaf_records(d)[ATOM][0]["routes"][ROUTE].update(status="partial" if COMPLETION else "complete")),
            ("unapproved held atom", lambda d: leaf_records(d)[HELD_ATOM][0]["routes"][ROUTE].update(grade=F(3, 4))),
            ("rewritten original criterion", lambda d: leaf_records(d)[ATOM][0]["acceptance"].append("forged criterion")),
            ("rewritten prior grade basis", lambda d: leaf_records(d)["E14.2"][0]["routes"][ROUTE].update(grade_basis="forged")),
            ("source deleted", lambda d: d["evidence"].pop()),
            ("forged reviewer approval", lambda d: d["scoring_revision"].update(review_status="accepted")),
        )
        if COMPLETION:
            mutations += (
                ("explicit grade-one injection", lambda d: leaf_records(d)[ATOM][0]["routes"][ROUTE].update(grade=F(1))),
                ("forged completion scope", lambda d: leaf_records(d)[ATOM][0]["routes"][ROUTE].update(completion_status_review="forged")),
                ("stale remaining condition", lambda d: leaf_records(d)[ATOM][0]["routes"][ROUTE].update(remaining_condition="forged")),
            )
        for name, edit in mutations:
            wrong = copy.deepcopy(self.pending)
            edit(wrong)
            with self.subTest(name=name):
                self.assertTrue(engine["validate"](vars(manager), wrong, candidate=True))
        wrong_version = copy.deepcopy(self.pending)
        wrong_version["map_version"] = "1.99.0"
        self.assertTrue(manager.validate(wrong_version, candidate=True))

    def test_independent_coordinator_exact_candidate_recount(self):
        independent = runpy.run_path(str(ROOT / "coordination/grade_transition.py"))
        with self.fixture_modules(pending=True):
            routes = set(self.pending_assessment["route_scores"])
            old = independent["validate_transition"](vars(coord), self.pending_assessment,
                    routes, self.pending_project, candidate=True, published=False)
            self.assertEqual(old["map_version"], PREDECESSOR)
            with self.assertRaises((coord.Invalid, ValueError)):
                independent["validate_transition"](vars(coord), self.pending_assessment,
                        routes, self.pending_project, candidate=False, published=False)
            with self.assertRaises((coord.Invalid, ValueError)):
                independent["validate_transition"](vars(coord), self.pending_assessment,
                        routes, self.pending_project, candidate=True, published=True)
            for name, edit in (
                ("graded total", lambda a: a["route_scores"].update({ROUTE: APPROVED["score"] + F(1, 5)})),
                ("completed weight", lambda a: a["route_credit_breakdown"][ROUTE].update(completed_weight=F(60))),
                ("wrong scope audit", lambda a: a["physical_supplier_audit"]["scope_grade_score_increment_rational"]
                                                .update({ROUTE: {"numerator": 99, "denominator": 5}})),
                ("false full closure", lambda a: a.update(assessment_state="reviewed")),
                ("false mathematical increment", lambda a: a["physical_supplier_audit"]["new_mathematical_score_increment_rational"]
                                                .update({ROUTE: {"numerator": 99, "denominator": 5}})),
            ):
                bad = copy.deepcopy(self.pending_assessment)
                edit(bad)
                with self.subTest(name=name), self.assertRaises((coord.Invalid, ValueError)):
                    independent["validate_transition"](vars(coord), bad, routes,
                            self.pending_project, candidate=True, published=False)
            # Independent ledger checking, not just the copied totals.
            with self.changed_plan(lambda p: p["decisions"].append(copy.deepcopy(p["decisions"][0]))):
                with self.assertRaises((coord.Invalid, ValueError)):
                    independent["validate_transition"](vars(coord), self.pending_assessment, routes,
                            self.pending_project, candidate=True, published=False)
            with self.changed_plan(lambda p: p["decisions"][0].update(
                    reviewer="Anthropic Claude Opus 5.6 /root/forged_reviewer")):
                with self.assertRaisesRegex(ValueError, "cross-family"):
                    independent["validate_transition"](vars(coord), self.pending_assessment, routes,
                            self.pending_project, candidate=True, published=False)

    def test_reviewed_receipt_and_publication(self):
        if CANDIDATE:
            # Explicit local flag only: the real receipt does not yet exist.
            with self.fixture_modules(), absent(self.fixture / RECEIPT):
                with self.assertRaises((ValueError, OSError)):
                    pin_api["verify_review"](self.plan, root=self.fixture)
            return
        # Default CI path demands exact accepted current bytes, not a synthetic
        # receipt or a proposed ledger. The earlier candidate tests are additional.
        live = read(HERE / "ledger.json")
        assessment = read(HERE / "assessment.json")
        self.assertEqual(live["map_version"], VERSION)
        self.assertEqual(assessment["assessment_state"], "reviewed")
        self.assertEqual(engine["validate"](vars(manager), live), [])
        self.assertEqual(manager.exact_json(engine["replay"](vars(manager), VERSION)),
                         manager.exact_json(live))
        verified = pin_api["verify_review"](self.plan, root=ROOT)
        pin_api["verify_programs"](self.plan, verified, root=ROOT)
        self.assertEqual(verified["blobs"]["n1/milestones/ledger.json"],
                         manager.git_blob((manager.exact_json(self.pending) + "\n").encode()))
        self.assertEqual(verified["blobs"]["n1/milestones/assessment.json"],
                         manager.git_blob((manager.exact_json(self.pending_assessment) + "\n").encode()))
        for field, value in (("candidate", "c" * 40), ("reviewer", self.plan["implementation_authors"][0]),
                             ("commit", "0" * 40)):
            record_path = self.fixture / RECEIPT
            changed = read(record_path)
            changed[field] = value
            with self.subTest(field=field), altered(record_path, json.dumps(changed).encode()):
                with self.assertRaises((ValueError, OSError)):
                    pin_api["verify_review"](self.plan, root=self.fixture)
        current = self.fixture / "n1/milestones/grade_transition.py"
        with altered(current, current.read_bytes() + b"\n# extra unreviewed code\n"):
            with self.assertRaises((ValueError, OSError)):
                pin_api["verify_programs"](self.plan, verified, root=self.fixture)
        pin_file = self.fixture / REVIEW_PIN
        corrupt = read(pin_file)
        corrupt["commit"] = corrupt["reading"]["candidate"]["commit"]
        with altered(pin_file, json.dumps(corrupt).encode()):
            with self.assertRaises((ValueError, OSError)):
                pin_api["verify_review"](self.plan, root=self.fixture)

        # The full coordinator publication check includes the post-assessment
        # immutable coordination pin, not merely its arithmetic recount.
        project = read(ROOT / "coordination/project.json")
        tasks = read(ROOT / "coordination/tasks.json")
        raw = (HERE / "assessment.json").read_bytes()
        coord.validate(project, assessment, tasks, raw, published=True)


class HistoricalAlternateAnchor(unittest.TestCase):
    def test_recursive_read_only_object_anchor(self):
        # A long chain of frozen historical runners must retain the actual
        # outer commit without altering those archived programs or refs.
        import os
        import subprocess
        old = HERE / "history/map_1_19_0/programs/n1/milestones/replay_grade_history.py"
        live = HERE / "replay_grade_history.py"
        code = r"""
import os, pathlib, runpy, subprocess, sys, tempfile
def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args]).decode().strip()
live, archived = [runpy.run_path(path) for path in sys.argv[1:]]
with tempfile.TemporaryDirectory() as directory:
    home = pathlib.Path(directory)
    root = home / "repo0"
    subprocess.run(["git", "init", "-q", "--object-format=sha1", str(root)], check=True)
    git(root, "-c", "user.name=fixture", "-c", "user.email=fixture@example.invalid",
        "commit", "-q", "--allow-empty", "-m", "exact outer object")
    sha = git(root, "rev-parse", "HEAD")
    prior = root
    for depth in range(1, 10):
        snap = home / ("repo" + str(depth))
        # Repeated new wrappers reset the chain; six following unmodified
        # archived wrappers exercise the deepest legacy replay.
        (live if depth <= 3 else archived)["attach_git_objects"](prior, snap, sha)
        assert git(snap, "rev-parse", "HEAD") == sha
        assert git(snap, "rev-parse", "refs/remotes/origin/main") == sha
        prior = snap
    assert os.environ["GIT_ALTERNATE_OBJECT_DIRECTORIES"].split(os.pathsep)[0] == str(root / ".git/objects")
    assert subprocess.run(["git", "-C", str(prior), "cat-file", "-e", "f"*40],
                          capture_output=True).returncode != 0
"""
        env = dict(os.environ)
        env.pop("GIT_ALTERNATE_OBJECT_DIRECTORIES", None)
        for key in ("GIT_DIR", "GIT_WORK_TREE", "GIT_OBJECT_DIRECTORY"):
            env.pop(key, None)
        result = subprocess.run([sys.executable, "-I", "-B", "-c", code, str(live), str(old)],
                                env=env, capture_output=True, text=True)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)


if __name__ == "__main__":
    unittest.main()
