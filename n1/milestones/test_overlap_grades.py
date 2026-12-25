"""Independent checks of map 1.13.0: the frozen start, six reviewed grades and nothing else."""
import base64
import copy
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import tempfile
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BEFORE = HERE / "history/map_1_12_0"
NOTES = ROOT / "n1/research/overlap_adjoint_20261205"
helpers = runpy.run_path(str(HERE / "test_overlap_spin.py"))
read, manager, coord, pins, nodes, leaves = (
    helpers[k] for k in ("read", "manager", "coord", "pins", "nodes", "leaves"))
ROUTE = "adjoint_overlap"
OTHERS = ("native_original", "native_corners", "wilson_majorana")
# Written by hand from the weights of the ledger. A grade 3/4 instead of 1/2 adds a quarter of the weight.
WEIGHTS = {"F01": Fraction(1), "D04.2": Fraction(4, 5), "D07.2": Fraction(4, 5), "D10.2": Fraction(8, 5),
           "E09": Fraction(1), "E11": Fraction(1)}
TOTALS = ["79.7", "79.95", "80.15", "80.35", "80.75", "81", "81.25"]
REFUSED = {"D03.2.2": Fraction(6, 5), "D09": Fraction(2), "D12": Fraction(1)}
FULL = {"native_original": "39.8", "native_corners": "37.8", "wilson_majorana": "72.7"}
MERGED = {"native_original": "34.8", "native_corners": "32.8", "wilson_majorana": "72.7"}


class OverlapGrades(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.old = read(BEFORE / "ledger.json")
        cls.before = read(BEFORE / "assessment.json")
        cls.plan = read(HERE / "overlap_grades_1_13.json")
        cls.ledger = manager.overlap_grades_ledger()
        cls.live = read(HERE / "ledger.json")["map_version"] == "1.13.0"

    def test_frozen_publication_replays_byte_for_byte(self):
        self.assertEqual(manager.validate(self.old), [])
        self.assertEqual(self.old, manager.overlap_spin_ledger())
        for name, content in manager.products(self.old).items():
            self.assertEqual(content.encode(), (BEFORE / name).read_bytes(), name)
        for name, blob in manager.GRADES_PINS.items():
            self.assertEqual(manager.git_blob((BEFORE / name).read_bytes()), blob)
        source = read(BEFORE / "project.json")["milestone_source"]
        self.assertEqual(source["assessment_blob"], manager.GRADES_PINS["assessment.json"])
        pins.verify(read(ROOT / "coordination/overlap_spin_assessment_pin_1_12.json"), source["commit"],
                    source["assessment_path"], source["assessment_blob"], (BEFORE / "assessment.json").read_bytes())

    def test_replay_is_deterministic_and_stored(self):
        self.assertEqual(manager.validate(self.ledger), [])
        text = manager.exact_json(manager.overlap_grades_ledger()) + "\n"
        self.assertEqual(text, manager.exact_json(self.ledger) + "\n")
        if self.live:
            self.assertEqual(text.encode(), (HERE / "ledger.json").read_bytes())
            for name, content in manager.products(self.ledger).items():
                self.assertEqual(content.encode(), (HERE / name).read_bytes(), name)

    def test_totals_by_an_own_count(self):
        """Weights and grades are added here again. No total comes from the program."""
        self.assertEqual({k: v for k, v in leaves(self.ledger).items() if k in WEIGHTS}, WEIGHTS)
        self.assertEqual({k: v for k, v in leaves(self.old).items() if k in REFUSED}, REFUSED)
        self.assertEqual(leaves(self.old), leaves(self.ledger))
        value = {"complete": Fraction(1), "partial": Fraction(1, 2), "open": Fraction(0), "blocked": Fraction(0)}
        table, weights = nodes(self.ledger), leaves(self.ledger)
        after = manager.assess(self.ledger)
        for route in (*OTHERS, ROUTE):
            total = sum(w * table[a]["routes"][route].get("grade", value[table[a]["routes"][route]["status"]])
                        for a, w in weights.items())
            self.assertEqual(total, Fraction(FULL.get(route, TOTALS[-1])))
            self.assertEqual(after["route_scores"][route], total)
            self.assertEqual(after["main_only_route_scores"][route], Fraction(MERGED.get(route, TOTALS[-1])))
            self.assertEqual(after["route_credit_breakdown"][route]["completed_weight"],
                             self.before["route_credit_breakdown"][route]["completed_weight"])
        self.assertEqual(after["route_credit_breakdown"][ROUTE]["completed_weight"], Fraction("59.4"))
        self.assertEqual(sum(WEIGHTS.values()) / 4, Fraction("1.55"))
        stages = self.ledger["scoring_revision"]["stages"]
        shown = lambda r: manager.exact_decimal(Fraction(r["numerator"], r["denominator"]))
        self.assertEqual([shown(s["route_scores_rational"][ROUTE]) for s in stages], TOTALS)
        self.assertEqual({shown(s["completed_weight_rational"][ROUTE]) for s in stages}, {"59.4"})
        self.assertEqual([s["stage"] for s in stages], ["before"] + ["grade of " + a for a in WEIGHTS])
        self.assertEqual(after["explicit_grade_count"], 6)
        self.assertEqual(after["grade_counts"][ROUTE]["3/4"], 6)
        self.assertEqual(after["atomic_status_counts"], self.before["atomic_status_counts"])

    def test_only_six_records_change(self):
        first, last = nodes(self.old), nodes(self.ledger)
        self.assertEqual(list(first), list(last))
        for name, node in first.items():
            for key in node:
                if key not in ("routes", "credit_parts"):
                    self.assertEqual(node[key], last[name][key], name)
            for route, state in node["routes"].items():
                new = last[name]["routes"][route]
                if route != ROUTE or name not in WEIGHTS:
                    self.assertEqual(state, new, name)
                    continue
                self.assertEqual((new["status"], new["grade"]), ("partial", Fraction(3, 4)))
                for ref in state["closure_evidence"]:
                    self.assertIn(ref, new["closure_evidence"])
                for text in state["hypothesis_checks"]:
                    self.assertIn(text, new["hypothesis_checks"])
                for text in state["excluded_claims"]:
                    self.assertIn(text, new["excluded_claims"])
                self.assertIn(state["closure_note"], new["closure_note"])
                self.assertTrue(new["remaining_condition"] and new["remaining_condition"] in new["grade_basis"])
                self.assertIn("conditional on the packets", " ".join(new["hypothesis_checks"]))
                self.assertIn("not a completion", " ".join(new["excluded_claims"]))
        for atom in REFUSED:
            self.assertNotIn("grade", last[atom]["routes"][ROUTE])

    def test_grades_are_those_of_the_signed_reviews(self):
        """The decision table and the F01 decision are read from the reviews of the other model family."""
        text = (NOTES / "overlap_grade_proposals_review_dec25.md").read_text()
        rows = {}
        for line in text.splitlines():
            cells = [c.strip() for c in line.strip("|").split("|")]
            if line.startswith("| ") and re.fullmatch(r"[A-F]\d\d(\.\d+)*", cells[0]):
                rows[cells[0]] = cells[1:4]
        self.assertEqual({a for a, r in rows.items() if r[2] == "3/4 (accept)"}, set(WEIGHTS) - {"F01"})
        self.assertEqual({a for a, r in rows.items() if r[2] == "1/2 (refuse)"}, set(REFUSED))
        self.assertEqual({r["atom"] for r in self.plan["refused"]}, set(REFUSED))
        first = (NOTES / "overlap_f01_grade_scope_dec25.md").read_text()
        self.assertIn("move the **partial grade from 1/2 to 3/4**", first)
        sources = {s["id"]: s for s in self.ledger["evidence"]}
        for name, reviewer in ((text, "OpenAI Dot (GPT-6 family)"), (first, "OpenAI Dot (GPT-6 family)")):
            self.assertIn("Reviewer: " + reviewer, name)
        for row in self.plan["decisions"]:
            state = nodes(self.ledger)[row["atom"]]["routes"][ROUTE]
            review = state["grade_review"]
            self.assertEqual((review["reviewer"], review["reviewer_family"].split()[0], review["author_family"].split()[0]),
                             ("OpenAI Dot", "OpenAI", "Anthropic"))
            [ref] = review["evidence"]
            self.assertEqual(sources[ref["source"]]["kind"], "scope_review")
            place = first if row["atom"] == "F01" else text
            for item in row["evidence"]:
                # Every note that carries the grade is pinned by the review itself.
                self.assertIn(item["source"] + ".md", place)
                self.assertIn(next(s["blob_sha"] for s in self.ledger["evidence"] if s["path"].endswith(item["source"] + ".md")),
                              place)
        # The error of the proposal, repeated in the table: half weights for the split gates.
        wrong = {a: Fraction(r[0]) for a, r in rows.items() if Fraction(r[0]) != leaves(self.old)[a]}
        noted = {r["atom"]: Fraction(r["stated"]) for r in self.plan["weight_correction"]["atoms"]}
        self.assertEqual(wrong, noted)
        self.assertEqual({a: 2 * w for a, w in wrong.items()}, {a: leaves(self.old)[a] for a in wrong})
        for snippet in ("add 1.55 points and not 1.15", "give 81.25 and not 80.85"):
            self.assertIn(snippet, self.plan["weight_correction"]["text"])
        # The signed addendum has the weights of the ledger and keeps every decision of the two reviews.
        addendum = (NOTES / "overlap_partial_grade_arithmetic_dec25.md").read_text()
        self.assertIn("Signed by OpenAI Dot", addendum)
        table = [[c.strip() for c in line.strip("|").split("|")] for line in addendum.splitlines()
                 if re.match(r"\| [A-F]\d\d", line)]
        self.assertEqual({r[0]: Fraction(r[1]) for r in table}, {a: leaves(self.old)[a] for a in [*rows, "F01"]})
        self.assertEqual({r[0] for r in table if r[3] == "3/4"}, set(WEIGHTS))
        self.assertEqual({r[0] for r in table if r[3] == "1/2 (refused)"}, set(REFUSED))
        self.assertEqual(sum(Fraction(r[4]) for r in table), Fraction(31, 20))
        self.assertEqual(sources[self.ledger["scoring_revision"]["weight_correction"]["review"]]["path"],
                         "n1/research/overlap_adjoint_20261205/overlap_partial_grade_arithmetic_dec25.md")

    def test_reject_ledger_substitutions(self):
        def closed(row, bad):
            row["F01"]["routes"][ROUTE].update(status="complete")

        def higher(row, bad):
            row["E09"]["routes"][ROUTE].update(grade=Fraction(1))

        def refused(row, bad):
            row["D09"]["routes"][ROUTE].update(copy.deepcopy(
                {k: row["E09"]["routes"][ROUTE][k] for k in ("grade", "grade_basis", "grade_review")}))

        def other_route(row, bad):
            row["E11"]["routes"]["wilson_majorana"].update(grade=Fraction(3, 4))

        def weight(row, bad):
            row["D10.2"].update(credit_units=9)

        def basis(row, bad):
            row["D04.2"]["routes"][ROUTE].update(grade_basis="All clauses are met.")

        def family(row, bad):
            row["D07.2"]["routes"][ROUTE]["grade_review"].update(reviewer_family="Anthropic Claude")

        def no_review(row, bad):
            state = row["E11"]["routes"][ROUTE]
            state["grade_review"].update(evidence=[{"source": state["closure_evidence"][0]["source"]}])

        def earlier(row, bad):
            row["E11"]["routes"][ROUTE]["closure_evidence"].pop(0)

        def limit(row, bad):
            row["D10.2"]["routes"][ROUTE]["excluded_claims"].pop(0)

        def note(row, bad):
            row["E09"]["routes"][ROUTE].update(closure_note="The supercurrent is constructed.")

        def guard(row, bad):
            bad["unscored_guardrails"].pop()

        def clause(row, bad):
            row["E09"]["acceptance"].pop()

        expected = {closed: "changed another field", higher: "outside the rule", refused: "unexpected change on D09",
                    other_route: "unexpected change on E11/wilson", weight: "changed weight", basis: "incomplete grade basis",
                    family: "another model family", no_review: "missing scope review", earlier: "lost on E11",
                    limit: "lost on D10.2", note: "lost on E09", guard: "unscored_guardrails", clause: "changed weight, clause"}
        with patch.object(manager, "validate_overlap_spin", lambda ledger: []):
            self.assertEqual(manager.validate(self.ledger), [])
            for change, message in expected.items():
                bad = copy.deepcopy(self.ledger)
                change(nodes(bad), bad)
                with self.subTest(change=change.__name__):
                    self.assertIn(message, " ".join(manager.validate(bad)))

            def total(bad):
                bad["scoring_revision"]["stages"][-1]["route_scores_rational"][ROUTE]["numerator"] += 1

            def award(bad):
                bad["scoring_revision"]["proof_decisions"].pop()

            def receipt(bad):
                revision = bad["scoring_revision"]
                other = "pending" if manager.GRADES_CODE_REVIEW else "accepted"
                self.assertNotEqual(revision["distinct_code_review"], other)
                revision.update(distinct_code_review=other)

            def main(bad):
                bad["assessed_main"] = "0" * 40

            for change in (total, award, receipt, main):
                bad = copy.deepcopy(self.ledger)
                change(bad)
                with self.subTest(change=change.__name__):
                    self.assertTrue(manager.validate(bad))

    def test_reject_changes_of_the_plan(self):
        """The plan is pinned. Its content is also checked, in case someone changes the pin with it."""
        def blob(plan):
            next(iter(plan["packets"].values()))["sources"]["overlap_composite_products_dec25"]["blob_sha"] = "0" * 40

        def completion(plan):
            plan["decisions"][0]["grade"] = "1"

        def lower(plan):
            plan["decisions"][0]["grade"] = "1/4"

        def twice(plan):
            plan["decisions"].append(copy.deepcopy(plan["decisions"][0]))

        def finished(plan):
            plan["decisions"][0]["atom"] = "C18"

        def predecessor(plan):
            plan["previous_ledger_blob"] = "0" * 40

        def nothing_left(plan):
            plan["decisions"][1]["remains"] = " "

        def same_family(plan):
            plan["decisions"][2]["review"]["reviewer_family"] = "Anthropic Claude Haiku 5.5"

        def refused(plan):
            plan["refused"].append(dict(plan["refused"][0], atom="E11"))

        def weight(plan):
            plan["weight_correction"]["atoms"][0]["ledger"] = "3/5"

        def no_proof(plan):
            plan["decisions"][4]["evidence"] = []

        with patch.object(manager, "validate_overlap_spin", lambda ledger: []):
            for change in (blob, completion, lower, twice, finished, predecessor, nothing_left, same_family, refused,
                           weight, no_proof):
                altered = copy.deepcopy(self.plan)
                change(altered)
                with self.subTest(change=change.__name__), patch.object(
                        manager, "grades_plan", lambda: copy.deepcopy(altered)):
                    try:
                        errors = manager.validate(manager.overlap_grades_ledger())
                    except (ValueError, KeyError) as exc:
                        errors = [str(exc)]
                    self.assertTrue(errors)
        with patch.object(manager, "GRADES_PLAN", "0" * 40), self.assertRaisesRegex(ValueError, "unexpected Git blob"):
            manager.overlap_grades_ledger()

    def test_sources_are_on_main(self):
        pin = read(ROOT / pins.GRADES_SOURCES_PIN)
        pins.verify_spin_sources(self.plan, manager.GRADES_MAIN, pin, stage="grades")
        for change in ("tree", "ancestry", "commit"):
            bad = copy.deepcopy(pin)
            if change == "tree":
                bad["trees"]["n1/research"] = bad["trees"]["n1"]
            elif change == "ancestry":
                bad["ancestry"] = []
            else:
                bad["commit"] = bad["ancestry"][0]
            with self.subTest(change=change), self.assertRaises(ValueError):
                pins.verify_spin_sources(self.plan, manager.GRADES_MAIN, bad, stage="grades")
        with self.assertRaises(ValueError):
            pins.verify_spin_sources(self.plan, manager.GRADES_MAIN, pin)
        known = subprocess.run(["git", "-C", str(ROOT), "cat-file", "-e", manager.GRADES_MAIN["commit"] + "^{commit}"],
                               capture_output=True).returncode == 0
        if known:
            self.assertEqual(pins.archive_spin_sources(self.plan, manager.GRADES_MAIN["commit"], "grades"), pin)

    def test_a_receipt_needs_its_pinned_reviewer(self):
        if manager.GRADES_CODE_REVIEW is not None:
            blobs = pins.verify_review(manager.GRADES_CODE_REVIEW, grades=True)
            self.assertEqual(set(blobs), set(pins.GRADES_REVIEWED))
            if self.live:
                self.assertEqual(manager.grades_reviewed_programs(), [])
            return
        self.assertNotIn("implementation_review", self.ledger["scoring_revision"])
        self.assertEqual(self.ledger["scoring_revision"]["review_status"], "pending")
        prior = manager.SPIN_CODE_REVIEW
        for record in (prior, dict(prior, path=pins.GRADES_REVIEW_PATH)):
            with self.assertRaises(ValueError):
                pins.verify_review(record, grades=True)
            with patch.object(manager, "GRADES_CODE_REVIEW", record):
                self.assertTrue(manager.validate(manager.overlap_grades_ledger()))

    def rehearsal(self):
        """A temporary folder in which map 1.13.0 is live and has no receipt."""
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        root = Path(temporary.name).resolve()
        folder = root / "n1/milestones"
        folder.mkdir(parents=True)
        for name in ("coordination", "n1/research"):
            (root / name).symlink_to(ROOT / name, target_is_directory=True)
        own = ("ledger.json", "assessment.json", "published_pin.py", Path(pins.GRADES_REVIEW_PATH).name,
               Path(pins.GRADES_REVIEW_PIN).name)
        for item in HERE.iterdir():
            if item.name not in own:
                (folder / item.name).symlink_to(item, target_is_directory=item.is_dir())
        shutil.copy(HERE / "published_pin.py", folder)
        for target, name, value in ((manager, "HERE", folder), (manager, "GRADES_CODE_REVIEW", None), (coord, "ROOT", root)):
            change = patch.object(target, name, value)
            change.start()
            self.addCleanup(change.stop)
        ledger = manager.overlap_grades_ledger()
        (folder / "ledger.json").write_text(manager.exact_json(ledger) + "\n")
        raw = (manager.exact_json(manager.assess(ledger)) + "\n").encode()
        (folder / "assessment.json").write_bytes(raw)
        return folder, ledger, raw

    def receipt(self, folder, ledger, raw, change=""):
        """Archive an invented candidate and review, both built from Git objects made here."""
        reader = self.plan["implementation_author"] if change == "author" else "A. Reader (test family)"
        root, name = folder.parents[1], lambda kind, data: hashlib.sha1(kind + b" %d\0" % len(data) + data).hexdigest()
        source = (HERE / "published_pin.py").read_text()
        unset = re.sub(r"^GRADES_REVIEWER = .*$", "GRADES_REVIEWER = None", source, count=1, flags=re.M)
        text = {p: (ROOT / p).read_bytes() for p in pins.GRADES_REVIEWED}
        text["n1/milestones/published_pin.py"] = unset.encode()
        text["n1/milestones/manage.py"] = re.sub(
            r"^GRADES_CODE_REVIEW = \{[^{}]*\}$", "GRADES_CODE_REVIEW = None",
            text["n1/milestones/manage.py"].decode(), count=1, flags=re.M).encode()
        text["n1/milestones/ledger.json"] = (manager.exact_json(ledger) + "\n").encode()
        text["n1/milestones/assessment.json"] = raw
        altered = {"plan": "n1/milestones/overlap_grades_1_13.json", "ledger": "n1/milestones/ledger.json",
                   "assessment": "n1/milestones/assessment.json", "program": "coordination/manage.py"}
        if change in altered:
            text[altered[change]] += b" "

        def tree(rows):
            return b"".join(mode + b" " + key.encode() + b"\0" + bytes.fromhex(sha) for key, (mode, sha) in sorted(rows.items()))

        def commit(files, parent, extra=None):
            rows = {place: {} for place in pins.SPIN_FOLDERS}
            for path, data in files.items():
                place, _, file = path.rpartition("/")
                rows[place][file] = b"100644", name(b"blob", data)
            if extra is not None:
                rows[extra]["other.md"] = b"100644", name(b"blob", b"other")
            trees = {}
            for place in reversed(pins.SPIN_FOLDERS):
                trees[place] = tree(rows[place])
                if place:
                    above, _, own = place.rpartition("/")
                    rows[above][own] = b"40000", name(b"tree", trees[place])
            head = b"tree " + name(b"tree", trees[""]).encode() + b"\n" + (b"parent " + parent.encode() + b"\n" if parent else b"")
            return head + b"author A <a> 0 +0000\ncommitter A <a> 0 +0000\n\ntest\n", trees

        first, trees = commit(text, "")
        candidate = name(b"commit", first)
        lines = ["# Review", "", "Reviewer: " + reader, "Candidate: " + candidate,
                 "Candidate tree: " + name(b"tree", trees[""]), "Decision: " + ("REJECT" if change == "reject" else "ACCEPT"), ""]
        lines += [f"- `{p}` " + name(b"blob", d) for p, d in text.items()]
        if change == "missing blob":
            lines.pop()
        review = ("\n".join(lines) + "\n").encode()
        later = dict(text, **{pins.GRADES_REVIEW_PATH: review})
        if change == "code after":
            later["n1/milestones/manage.py"] += b" "
        parent = name(b"commit", commit(text, "", extra="n1")[0]) if change == "unrelated" else candidate
        second, after = commit(later, parent, extra="coordination" if change == "extra file" else None)
        encode = lambda data: base64.b64encode(data).decode()
        pin = {"commit": encode(second), "trees": [encode(after[k]) for k in ("", "n1", "n1/milestones")],
               "reading": {side: {"commit": encode(c), "trees": {k: encode(v) for k, v in t.items()}}
                           for side, (c, t) in (("candidate", (first, trees)), ("review", (second, after)))}}
        (root / pins.GRADES_REVIEW_PATH).write_bytes(review)
        (root / pins.GRADES_REVIEW_PIN).write_text(json.dumps(pin))
        (folder / "published_pin.py").write_text(unset.replace("GRADES_REVIEWER = None", f"GRADES_REVIEWER = {reader!r}", 1))
        return {"path": pins.GRADES_REVIEW_PATH, "commit": name(b"commit", second), "blob_sha": name(b"blob", review),
                "candidate": candidate, "reviewer": reader}

    def test_a_receipt_binds_the_exact_candidate(self):
        folder, ledger, raw = self.rehearsal()
        self.assertEqual(manager.validate(ledger), [])
        routes = set((*OTHERS, ROUTE))

        def run(change=""):
            with patch.object(manager, "GRADES_CODE_REVIEW", self.receipt(folder, ledger, raw, change)):
                final = manager.overlap_grades_ledger()
                (folder / "ledger.json").write_text(manager.exact_json(final) + "\n")
                after = json.loads(manager.exact_json(manager.assess(final)), parse_float=Fraction)
                try:
                    coord.validate_overlap_grades_assessment(after, routes)
                    second = []
                except coord.Invalid as exc:
                    second = [str(exc)]
                return after, manager.validate(final), manager.grades_reviewed_programs(), second

        with patch.object(manager, "validate_overlap_spin", lambda ledger: []):
            after, errors, programs, second = run()
            self.assertEqual((errors, programs, second), ([], [], []))
            self.assertEqual(after["assessment_state"], "reviewed")
            self.assertEqual(after["route_scores"][ROUTE], Fraction("81.25"))
            messages = {"reject": "one decision ACCEPT", "missing blob": "reviewed blob", "author": "author cannot review",
                        "unrelated": "reviewer or candidate disagrees", "extra file": "more than the review",
                        "code after": "more than the review"}
            for change, message in messages.items():
                with self.subTest(change=change):
                    _, errors, programs, second = run(change)
                    for found in (errors, programs, second):
                        self.assertIn(message, " ".join(found))
            for change, message in (("plan", "another plan"), ("ledger", "another ledger.json"),
                                    ("assessment", "another assessment.json")):
                with self.subTest(change=change):
                    self.assertIn(message, " ".join(run(change)[1]))
            self.assertIn("not the reviewed one: coordination/manage.py", " ".join(run("program")[2]))

    def test_coordination_recounts_the_assessment(self):
        folder, ledger, raw = self.rehearsal()
        after, routes = json.loads(raw, parse_float=Fraction), set((*OTHERS, ROUTE))
        self.assertEqual(coord.validate_overlap_grades_assessment(after, routes), self.before)
        # The chain goes on with the archived 1.12.0 ledger although 1.13.0 is live.
        self.assertEqual(coord.validate_overlap_spin_assessment(self.before, routes),
                         read(HERE / "history/map_1_11_0_mixed/assessment.json"))

        def total(bad):
            bad["route_scores"][ROUTE] += Fraction(1, 10)

        def stated(bad):
            bad["route_scores"][ROUTE] = Fraction("80.85")

        def count(bad):
            bad["grade_counts"][ROUTE]["3/4"] += 1

        def parent(bad):
            bad["refined_milestones"]["D10"]["route_credit"][ROUTE] += Fraction(1, 10)

        def completed(bad):
            bad["route_credit_breakdown"][ROUTE]["completed_weight"] += 1

        def other(bad):
            bad["categories"][3]["scores"]["wilson_majorana"] += 1

        def state(bad):
            bad["assessment_state"] = "reviewed"

        for change in (total, stated, count, parent, completed, other, state):
            bad = copy.deepcopy(after)
            change(bad)
            with self.subTest(change=change.__name__), self.assertRaises(coord.Invalid):
                coord.validate_overlap_grades_assessment(bad, routes)
        for name, change in (
                ("other route", lambda row: row["C16"]["routes"]["wilson_majorana"].update(closure_note="")),
                ("weight", lambda row: row["D10.2"].update(credit_units=9)),
                ("grade", lambda row: row["E09"]["routes"][ROUTE].update(grade=Fraction(1))),
                ("refused", lambda row: row["D12"]["routes"][ROUTE].update(grade=Fraction(3, 4))),
                ("basis", lambda row: row["F01"]["routes"][ROUTE].update(grade_basis="All is met.")),
                ("exclusion", lambda row: row["E11"]["routes"][ROUTE]["excluded_claims"].pop()),
                ("family", lambda row: row["E11"]["routes"][ROUTE]["grade_review"].update(reviewer_family="Anthropic")),
                ("award", lambda row: row["D10.2"]["routes"][ROUTE].update(status="complete"))):
            bad = copy.deepcopy(ledger)
            change(nodes(bad))
            (folder / "ledger.json").write_text(manager.exact_json(bad))
            with self.subTest(ledger=name), self.assertRaises(coord.Invalid):
                coord.validate_overlap_grades_assessment(after, routes)

    def test_coordination_accepts_and_renders_the_snapshot(self):
        folder, ledger, raw = self.rehearsal()
        after = json.loads(raw, parse_float=Fraction)
        project, tasks = read(BEFORE / "project.json"), read(ROOT / "coordination/tasks.json")
        main = manager.GRADES_MAIN["commit"]
        project["milestone_source"].update(
            pending_pins=["commit", "pull_request"], commit=coord.PLACEHOLDER_COMMIT, pull_request=0,
            assessment_blob=manager.git_blob(raw), proof_commit=main, assessed_main=main)
        coord.validate(project, after, tasks, raw)
        report = coord.render(project, after, tasks)
        for snippet in ("overlap_grades_1_13.md", "overlap_grade_proposals_review_dec25.md", "overlap_f01_grade_scope_dec25.md",
                        "103 atomic gates", "Higher partial grades", "F01, D04.2, D07.2, D10.2, E09, E11", "81.25/100",
                        "No gate is completed", "D10.2: 1/2 to 3/4", "D03.2.2, D09, D12", "81.25 and not 80.85"):
            self.assertIn(snippet, report)
        self.assertNotIn("New completions", report)
        with self.assertRaises(coord.Invalid):
            coord.validate(project, after, tasks, raw, published=True)

    def test_pages_show_the_basis_and_the_open_part(self):
        catalog, front = (manager.products(self.ledger)[k] for k in ("catalog.md", "README.md"))
        for row in self.plan["decisions"]:
            self.assertEqual(catalog.count(row["met"] + " What remains: " + row["remains"]), 1, row["atom"])
        self.assertEqual(catalog.count("Grade accepted by OpenAI Dot (OpenAI GPT-6)."), 6)
        for snippet in ("**Correction of the stated weights.**", "Three proposals were refused", "All six gates stay partial",
                        "| D10.2 | 1.6 | 1/2 to 3/4 |", "| E11 | 1 | 1/2 to 3/4 | 39.8 | 37.8 | 72.7 | 81.25 | 59.4 |"):
            self.assertIn(snippet, front)
        text = " ".join((HERE / "overlap_grades_1_13.md").read_text().split())
        for snippet in ("81.25", "80.85", "59.4", "D03.2.2", "D09", "D12"):
            self.assertIn(snippet, text)


if __name__ == "__main__":
    unittest.main(verbosity=2)
