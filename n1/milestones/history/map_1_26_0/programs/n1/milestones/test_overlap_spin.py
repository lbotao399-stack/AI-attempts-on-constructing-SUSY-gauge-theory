"""Independent checks of map 1.12.0: the frozen start, the neutral change of spin and three decisions."""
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
BEFORE = HERE / "history/map_1_11_0_mixed"
FINAL = HERE / "history/map_1_12_0"
NOTES = ROOT / "n1/research/overlap_adjoint_20261205"
helpers = runpy.run_path(str(HERE / "test_ordered_ward.py"))
read, manager, coord, pins = (helpers[k] for k in ("read", "manager", "coord", "pins"))
ROUTE = "adjoint_overlap"
OTHERS = ("native_original", "native_corners", "wilson_majorana")
FULL = {"native_original": "39.8", "native_corners": "37.8", "wilson_majorana": "72.7"}
MERGED = {"native_original": "34.8", "native_corners": "32.8", "wilson_majorana": "72.7"}
TOTALS = {"before": "77.9", "transfer": "77.9", "decision C18": "78.4", "decision C14.2": "79.2", "decision B09": "79.7"}
COMPLETED = {"before": "55.8", "transfer": "55.8", "decision C18": "56.8", "decision C14.2": "58.4", "decision B09": "59.4"}
DECISIONS = {"C18": Fraction(1), "C14.2": Fraction(8, 5), "B09": Fraction(1)}
FITTED = {"C16", "C17", "D02", "D02.1", "D02.2", "D05", "B08", "B08.5", "B09"}

# Names of the former spin. No text of the route may use them, without exception.
FORBIDDEN = re.compile(r"\bAP\b|thermal|temporal-antiperiodic|antiperiodic spin time|spin time antiperiodic", re.I)
# "Seam" and "periodic" remain useful words. Every phrase that may contain them is listed here.
ALLOWED = (
    "antiperiodic on all four axes", "antiperiodic spin on the other three axes",
    "eriodic links", "eriodic gauge links", "inks periodic", "inks are periodic", "links, which stay periodic",
    "spin that is periodic on some axis",
    "four antiperiodic spin directions", "The four seams are declared",
    "seams of all four axes", "ll four seams", "four spin seams", "all seams", "choice of seams", "real seam signs",
    "the seam signs of the current on all axes", "with the seam signs on all axes", "takes all seam signs",
    "do not depend on the seam signs", "see the time seam only", "see no seam", "seams move to infinity on all axes",
    "signs on the spatial seams", "moves a seam back",
    "the seams and the spin boundary are those of the route description",
)
# These two leaves repeat a shared clause word for word in the route list. The clause stays, and the
# criterion says how to read "thermal" in it.
SHARED_CLAUSES = {"B08.3.2": "with both thermal orientations", "B08.3.4": "thermal image"}


def nodes(ledger):
    found = {}

    def walk(node):
        found[node["id"]] = node
        for child in node.get("credit_parts", []):
            walk(child)

    for milestone in ledger["milestones"]:
        walk(milestone)
    return found


def leaves(ledger):
    """An own recursive count of the weights."""
    found = {}

    def walk(node, weight):
        if "credit_parts" not in node:
            found[node["id"]] = weight
        for child in node.get("credit_parts", []):
            walk(child, Fraction(child["credit_units"], node["credit_divisor"]))

    for milestone in ledger["milestones"]:
        walk(milestone, Fraction(milestone["weight"]))
    return found


def record_texts(node):
    state = node["routes"][ROUTE]
    yield from (state[k] for k in ("closure_note", "next_action", "remaining_condition") if state.get(k))
    yield from state["hypothesis_checks"] + state["excluded_claims"]
    for ref in state["closure_evidence"]:
        yield from (ref[k] for k in ("sections", "scope") if ref.get(k))
    yield from node.get("route_acceptance", {}).get(ROUTE, [])


def expand(cell):
    """Read a list such as A02–A09, B08.3.1–B08.3.6 of the transfer tables."""
    result = []
    for item in cell.split(","):
        first, _, last = item.strip().partition("–")
        if last:
            stem, start = re.fullmatch(r"(.*?)(\d+)", first).groups()
            stop = re.fullmatch(r"(.*?)(\d+)", last).group(2)
            result += [f"{stem}{n:0{len(start)}d}" for n in range(int(start), int(stop) + 1)]
        else:
            result.append(first)
    return result


def table(name, heading):
    text = (NOTES / name).read_text().split(heading, 1)[1]
    rows = []
    for line in text.splitlines():
        if line.startswith("|"):
            rows.append([c.strip() for c in line.strip("|").split("|")])
        elif rows:
            return rows[2:]
    raise AssertionError("missing table in " + name)


class OverlapSpin(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.old = read(BEFORE / "ledger.json")
        cls.before = read(BEFORE / "assessment.json")
        cls.plan = read(HERE / "overlap_spin_1_12.json")
        cls.candidate = manager.SPIN_MAIN is None
        cls.neutral = manager.overlap_spin_ledger(candidate=cls.candidate, decisions=0)
        cls.ledger = manager.overlap_spin_ledger(candidate=cls.candidate)
        cls.after = json.loads(manager.exact_json(manager.assess(cls.ledger)), parse_float=Fraction)
        cls.records = {r["atom"]: r for r in cls.plan["records"]}

    def check(self, ledger):
        return manager.validate(ledger, candidate=self.candidate)

    def test_frozen_publication_replays_byte_for_byte(self):
        self.assertEqual(manager.validate(self.old), [])
        self.assertEqual(self.old, manager.spectral_sources_ledger())
        self.assertEqual((manager.exact_json(self.old) + "\n").encode(), (BEFORE / "ledger.json").read_bytes())
        for name, content in manager.products(self.old).items():
            self.assertEqual(content.encode(), (BEFORE / name).read_bytes(), name)
        for name, blob in manager.SPIN_PINS.items():
            self.assertEqual(manager.git_blob((BEFORE / name).read_bytes()), blob)
        source = read(BEFORE / "project.json")["milestone_source"]
        self.assertEqual(source["assessment_blob"], manager.SPIN_PINS["assessment.json"])
        pins.verify(read(ROOT / "coordination/overlap_mixed_assessment_pin_1_11.json"), source["commit"],
                    source["assessment_path"], source["assessment_blob"], (BEFORE / "assessment.json").read_bytes())

    def test_replay_is_deterministic_and_stored(self):
        self.assertEqual(self.check(self.ledger), [])
        text = manager.exact_json(manager.overlap_spin_ledger(candidate=self.candidate)) + "\n"
        self.assertEqual(text, manager.exact_json(self.ledger) + "\n")
        self.assertEqual(text.encode(), (FINAL / "ledger.json").read_bytes())
        for name, content in manager.products(self.ledger).items():
            self.assertEqual(content.encode(), (FINAL / name).read_bytes(), name)

    def test_totals_of_every_stage(self):
        stages = self.ledger["scoring_revision"]["stages"]
        self.assertEqual([s["stage"] for s in stages], list(TOTALS))
        shown = lambda r: manager.exact_decimal(Fraction(r["numerator"], r["denominator"]))
        for stage in stages:
            total = TOTALS[stage["stage"]]
            self.assertEqual({r: shown(v) for r, v in stage["route_scores_rational"].items()}, {**FULL, ROUTE: total})
            self.assertEqual({r: shown(v) for r, v in stage["main_only_route_scores_rational"].items()},
                             {**MERGED, ROUTE: total})
            self.assertEqual(shown(stage["headline_score_rational"]), total)
            self.assertEqual(shown(stage["completed_weight_rational"][ROUTE]), COMPLETED[stage["stage"]])
            for route in OTHERS:
                self.assertEqual(stage["completed_weight_rational"][route], stages[0]["completed_weight_rational"][route])
        self.assertEqual(self.after["route_credit_breakdown"][ROUTE]["completed_weight"], Fraction(COMPLETED["decision B09"]))
        self.assertEqual([len(s["grade_changes"]) for s in stages], [0, 0, 1, 1, 1])
        self.assertEqual(self.after["physical_supplier_audit"]["accounting_only_score_increment_rational"],
                         {r: {"numerator": 0, "denominator": 1} for r in (*OTHERS, ROUTE)})
        self.assertEqual(self.after["physical_supplier_audit"]["new_mathematical_score_increment_rational"][ROUTE],
                         {"numerator": 9, "denominator": 5})
        # Recount without the program.
        grades = {"complete": Fraction(1), "partial": Fraction(1, 2), "open": Fraction(0), "blocked": Fraction(0)}
        for ledger, total in ((self.old, "77.9"), (self.neutral, "77.9"), (self.ledger, "79.7")):
            tree, weights = nodes(ledger), leaves(ledger)
            score = sum(w * grades[tree[k]["routes"][ROUTE]["status"]] for k, w in weights.items())
            self.assertEqual((sum(weights.values()), len(weights)), (100, 103))
            self.assertEqual(score, Fraction(total))
            done = sum(w for k, w in weights.items() if tree[k]["routes"][ROUTE]["status"] == "complete")
            self.assertEqual(done, Fraction(COMPLETED["decision B09" if ledger is self.ledger else "before"]))

    def test_the_change_of_spin_is_neutral(self):
        self.assertEqual(manager.spin_neutrality(self.old, self.neutral, self.plan), None)
        old, new = nodes(self.old), nodes(self.neutral)
        self.assertEqual(list(old), list(new))
        self.assertEqual(leaves(self.old), leaves(self.neutral))
        for name, node in old.items():
            for route in OTHERS:
                self.assertEqual(manager.exact_json(node["routes"][route]), manager.exact_json(new[name]["routes"][route]))
            for key in ("title", "acceptance", "dependencies", "current_gap", "next_action", "evidence", "scope_note"):
                self.assertEqual(node.get(key), new[name].get(key), name)
            self.assertEqual(node["routes"][ROUTE]["status"], new[name]["routes"][ROUTE]["status"])
            self.assertNotIn("grade", new[name]["routes"][ROUTE])
        # After the decisions the other routes are still the same.
        for name, node in nodes(self.ledger).items():
            for route in OTHERS:
                self.assertEqual(old[name]["routes"][route], node["routes"][route])
        self.assertEqual(self.old["evidence"], self.ledger["evidence"][:len(self.old["evidence"])])

    def test_every_record_names_the_spin_and_its_row(self):
        rows = {}
        for number, row in enumerate(table("overlap_antiperiodic_transfer_dec25.md", "## 2. Result"), 1):
            for atom in expand(row[1]):
                self.assertNotIn(atom, rows)
                rows[atom] = number
            self.assertEqual(len(expand(row[1])), int(row[2]))
        old, new = nodes(self.old), nodes(self.neutral)
        complete = {k for k, n in old.items() if n["routes"][ROUTE]["status"] == "complete"}
        self.assertEqual(set(rows), complete)
        self.assertEqual(len(complete), 75)
        note = {}
        for row in table("overlap_antiperiodic_partials_dec25.md", "Per leaf, with the items used:"):
            for atom in expand(row[0]):
                note[atom] = row[1].replace("\\", ""), row[2]
        leaf = {k for k, n in old.items() if n["routes"][ROUTE]["status"] == "partial" and "credit_parts" not in n}
        self.assertEqual((set(note), len(note)), (leaf, 33))
        lines, ids = self.plan["lines"], {}
        for packet in self.plan["packets"].values():
            ids.update({k: packet["commit"] + ":" + v["path"] for k, v in packet["sources"].items()})
        for name, node in new.items():
            state = node["routes"][ROUTE]
            first, sources = state["hypothesis_checks"][0], [r["source"] for r in state["closure_evidence"]]
            self.assertTrue(first.startswith("Majorana field antiperiodic on all four axes. "), name)
            self.assertIn(lines["H1"], state["hypothesis_checks"])
            self.assertEqual(sum(lines[k] in state["hypothesis_checks"] for k in ("H2", "H2_center")), 1, name)
            self.assertTrue(state["hypothesis_checks"][1].startswith("Mass and coupling of this "), name)
            for key in ("X1", "X2", "X4"):
                self.assertIn(lines[key], state["excluded_claims"], name)
            self.assertIn(ids["overlap_spin_scope_1_12"], sources)
            if name in FITTED:
                for key in ("H7", "H8", "H9", "H10", "H11"):
                    self.assertIn(lines[key], state["hypothesis_checks"], name)
                for key in ("X5", "X6", "X7", "X8", "X9"):
                    self.assertIn(lines[key], state["excluded_claims"], name)
            if name in complete:
                self.assertIn(f"Transfer note, section 2, row {rows[name]}", first, name)
                self.assertIn(ids["spin_transfer"], sources)
            else:
                cited = re.search(r"sections 2 and 3, leaf ([A-F0-9.]+?)[,:] ", first).group(1)
                self.assertTrue(cited == name or cited.startswith(name + "."), name)
                self.assertIn(ids["spin_partials"], sources)
                for number in re.findall(r"\d", note[cited][1]):
                    self.assertIn(number, re.search(r"items? (.*?)(?: of the transfer note)", first).group(1), name)
        # Eighteen leaves have a shared clause with a word tied to the former seam. A01, A07 and B09 only
        # describe a distinction there.
        reread = {k for k, n in new.items() if lines["reading"] in n["routes"][ROUTE]["hypothesis_checks"]}
        self.assertEqual(reread | {"A01", "A07", "B09"}, set(self.plan["reading"]["reread"]))
        self.assertEqual(len(self.plan["reading"]["reread"]), 21)
        clause = re.compile("thermal|seam|spin boundary", re.I)
        words = {k for k, n in new.items() if any(clause.search(t) for t in n["acceptance"])}
        self.assertLessEqual({k for k in words if "credit_parts" not in new[k]} | {"B08.3.6"}, reread | {"A01", "A07", "B09"})
        # The three records with an external center background keep it as a variable.
        self.assertEqual({k for k, n in new.items() if lines["H2_center"] in n["routes"][ROUTE]["hypothesis_checks"]},
                         {"A09", "D11", "E01"})

    def test_every_record_cites_the_review_of_its_group(self):
        """The reviewers count the leaves in their own table. No number here comes from the plan."""
        ids = {}
        for packet in self.plan["packets"].values():
            ids.update({k: packet["commit"] + ":" + v["path"] for k, v in packet["sources"].items()})
        review = ids["spin_group_reviews"]
        printed = {r[0]: (int(r[1]), int(r[2])) for r in table("overlap_spin_criterion_dec25.md", "## 4. Questions 4 and 5")}
        old, new, last = nodes(self.old), nodes(self.neutral), nodes(self.ledger)
        counted = {}
        for name in leaves(self.old):
            row = counted.setdefault(name[0], [0, 0])
            row[{"complete": 0, "partial": 1}[old[name]["routes"][ROUTE]["status"]]] += 1
        self.assertEqual(printed, {k: tuple(v) for k, v in counted.items()})
        self.assertEqual(printed, {"A": (9, 0), "B": (20, 1), "C": (17, 2), "D": (10, 10), "E": (14, 10), "F": (0, 10)})
        # The D count of the review record includes the parents.
        text = (NOTES / "overlap_spin_reviews_dec25.md").read_text()
        both = [sum(n["routes"][ROUTE]["status"] == s for k, n in old.items() if k[0] == "D") for s in ("complete", "partial")]
        self.assertIn(f"Retain {both[0]} complete and {both[1]} partial records", text)
        items = {"A": ("3, item 1", "heat_audit"), "B": ("3, item 1", "heat_audit"), "C": ("3, item 1", "heat_audit"),
                 "D": ("3, item 2", "folded_review"), "E": ("3, item 3", "heat_audit"), "F": ("3, item 3", "heat_audit")}
        proofs = {"A": ("regulator",), "B": ("regulator", "criterion_review"), "C": ("blocking",), "D": ("limits",),
                  "E": ("currents",), "F": ("currents",)}
        for name, node in new.items():
            state = node["routes"][ROUTE]
            refs = {r["source"]: r for r in state["closure_evidence"]}
            section, reader = items[name[0]]
            self.assertEqual(refs[review]["sections"], section, name)
            self.assertIn("/root/" + reader, refs[review]["scope"])
            self.assertIn(ids["spin_criterion_review"], refs, name)
            own = {ids[("spin_" if k == "criterion_review" else "retain_") + k] for k in proofs[name[0]]}
            self.assertTrue(own & set(refs), name)
            self.assertTrue(state["hypothesis_checks"][2].startswith("Second transfer for this spin, by OpenAI Codex"), name)
            # The records of the proposal stay beside them.
            self.assertIn(ids["overlap_spin_scope_1_12"], refs, name)
            self.assertIn(review, {r["source"] for r in last[name]["routes"][ROUTE]["closure_evidence"]}, name)
        for group in self.plan["retention_reviews"]:
            for note in group["notes"]:
                packet = self.plan["packets"]["pr848"]
                item = packet["sources"][note["source"]]
                self.assertEqual("later_change" in note, note["reviewed_blob"] != item["blob_sha"], note["source"])
                if self.has_commit(note["reviewed_commit"]):
                    found = subprocess.check_output(["git", "-C", str(ROOT), "rev-parse", note["reviewed_commit"] + ":"
                                                     + item["path"]], text=True).strip()
                    self.assertEqual(found, note["reviewed_blob"])
        for name in ("README.md", "catalog.md", "ledger.json"):
            for sentence in re.findall(r"[^.]*external referee[^.]*", manager.products(self.ledger).get(name, "")
                                       or manager.exact_json(self.ledger)):
                self.assertRegex(sentence, "(?i)not external referee|none of them is external referee")

        def leaf_count(plan):
            plan["retention_reviews"][1]["leaves"]["D"]["complete"] += 1

        def review_removed(plan):
            row = next(r for r in plan["records"] if r["atom"] == "F05")
            row["evidence"] = [e for e in row["evidence"] if e["source"] != "spin_group_reviews"]

        for change, message in ((leaf_count, "leaf counts disagree"), (review_removed, "missing group review on F05")):
            plan = copy.deepcopy(self.plan)
            change(plan)
            with self.subTest(change=change.__name__), patch.object(manager, "spin_plan", lambda: copy.deepcopy(plan)):
                forged = manager.overlap_spin_ledger(candidate=self.candidate)
                self.assertIn(message, " ".join(self.check(forged)))

    def test_replaced_evidence_and_corrected_words(self):
        tree, lines = nodes(self.neutral), self.plan["lines"]
        state = lambda name: tree[name]["routes"][ROUTE]
        refs = lambda name: {r["source"].rsplit("/", 1)[1]: r["sections"] for r in state(name)["closure_evidence"]}
        checks = lambda name: " ".join(state(name)["hypothesis_checks"])
        # D02.1: the unmodified alternative on the fitted family.
        self.assertEqual(refs("D02.1")["overlap_mixed_expanding_dec25.md"], "1 and 2")
        self.assertFalse([k for k in refs("D02.1") if "valence" in k])
        self.assertNotIn(lines["H5"], state("D02.1")["hypothesis_checks"])
        for key in ("H7", "H8", "H9", "H10", "H11"):
            self.assertIn(lines[key], state("D02.1")["hypothesis_checks"])
        # D05: the matched Wick test on the unit torus with the four-sign pressure.
        self.assertIn("matched Wick test on the unit torus", checks("D05"))
        self.assertIn("overlap_spin_pressure_dec25.md", refs("D05"))
        self.assertIn(lines["margin"], state("D05")["excluded_claims"])
        # C14.1: its window. E13.1: the sharp moments and the window of the common extension.
        self.assertIn("a/sqrt(ell) <= m <= a with ell = 1 + log beta", checks("C14.1"))
        self.assertEqual(refs("C14.1")["overlap_spin_blocking_dec25.md"], "3")
        self.assertIn("beta^(-1/4) <= m <= 1 for the common extension", checks("E13.1"))
        self.assertEqual(refs("E13.1")["overlap_spin_pressure_dec25.md"], "2 and 5")
        self.assertIn("overlap_massless_boxes_dec23.md", refs("E13.1"))
        # B08: an absolute scale on the fitted trajectory itself, fixed before the target.
        for name in ("B08", "B08.2", "B08.2.2", "B08.2.2.2", "B08.5"):
            self.assertIn(lines["scale"], state(name)["hypothesis_checks"], name)
            self.assertIn("overlap_spin_axis_dec25.md", refs(name), name)
        self.assertIn("B08.5 and C16", refs("B08.2.2.2")["overlap_spin_criterion_dec25.md"])
        for k in [key for key in tree if key.startswith("B08")] + ["B09", "C16"]:
            self.assertIn("overlap_fitted_calibration_dec25.md", refs(k))
            self.assertIn("overlap_fitted_calibration_review_dec25.md", refs(k))
            self.assertIn("both prescribed distances at every i>=0, N>=1", checks(k))
            self.assertIn("No uniform lower bound or equality with the separate K0 coupling", checks(k))
            for key in ("H7", "H8", "H9", "H10", "H11"):
                self.assertIn(lines[key], state(k)["hypothesis_checks"], k)
        final = nodes(self.ledger)["B09"]["routes"][ROUTE]
        self.assertIn(lines["scale"], final["hypothesis_checks"])
        self.assertLessEqual({"overlap_fitted_calibration_dec25.md", "overlap_fitted_calibration_review_dec25.md"},
                             {r["source"].rsplit("/", 1)[1] for r in final["closure_evidence"]})
        self.assertIn("vanishes at this mass for every coupling", state("B08.2.2.2")["closure_note"])
        note = " ".join((NOTES / "overlap_spin_criterion_dec25.md").read_text().split())
        self.assertIn("gives all absolute scales at once with one such $h$", note)
        self.assertIn("with no asserted computable onset", note)
        # The covariance of the instruction law is proved and no longer a hypothesis.
        self.assertIn("This is proved in sections 1 and 2 of overlap_spin_repair_dec25.md", lines["H11"])
        for name in FITTED:
            self.assertIn("overlap_spin_repair_dec25.md", refs(name), name)
        # Charge on renormalized labels, and the meaning of the trace.
        after = nodes(self.ledger)
        for name in ("C16", "C17", "D02", "D02.2", "D05", "B08", "B08.5", "B09", "C18", "C14.2", "C14"):
            self.assertIn(lines["charge"], after[name]["routes"][ROUTE]["excluded_claims"], name)
        self.assertIn("preserved only modulo four", after["B09"]["routes"][ROUTE]["closure_note"])
        for name in ("A01", "B09"):
            self.assertIn(lines["trace"], after[name]["routes"][ROUTE]["excluded_claims"])
        route = next(r for r in self.ledger["routes"] if r["id"] == ROUTE)
        texts = route["prescription"] + [t for n in after.values() for t in record_texts(n)]
        self.assertFalse([t for t in texts if re.search("trace over states|trace over a", t)])
        self.assertTrue(any("fixes the boundary condition only" in t for t in route["prescription"]))

    def test_no_old_name_of_the_spin_survives(self):
        used, kept, removed = set(), set(), 0
        old, new = nodes(self.old), nodes(self.ledger)
        for name, node in list(nodes(self.neutral).items()) + list(new.items()):
            texts = list(record_texts(node))
            for text in list(texts):
                if text in node["acceptance"] and SHARED_CLAUSES.get(name, "\0") in text:
                    kept.add(name)
                    texts.remove(text)
            for text in texts:
                self.assertIsNone(FORBIDDEN.search(text), (name, text))
                rest = text
                for phrase in ALLOWED:
                    if phrase in rest:
                        used.add(phrase)
                        rest = rest.replace(phrase, "")
                self.assertIsNone(re.search("seam|periodic", rest, re.I), (name, text))
            for text in record_texts(old[name]):
                if re.search(r"\bAP\b|seam|thermal|periodic", text, re.I) and text not in node["acceptance"]:
                    removed += 1
                    self.assertNotIn(text, texts, name)
        self.assertEqual(kept, set(SHARED_CLAUSES))
        self.assertLessEqual(kept, set(self.plan["reading"]["reread"]))
        self.assertEqual(set(ALLOWED), used, "an exception that nothing needs")
        self.assertGreater(removed, 200)
        self.assertEqual(manager.spin_words(self.ledger), [])
        route = next(r for r in self.ledger["routes"] if r["id"] == ROUTE)
        self.assertIsNone(FORBIDDEN.search(route["description"]))
        self.assertIn("Majorana field antiperiodic on all four axes", route["description"])
        self.assertEqual(len(route["prescription"]), 6)
        copies = [k for k, n in new.items() if route["description"] in n.get("route_acceptance", {}).get(ROUTE, [])]
        self.assertEqual(len(copies), 34)

    def test_three_decisions_with_their_people_and_conditions(self):
        decisions = self.ledger["scoring_revision"]["proof_decisions"]
        self.assertEqual({d["atom"]: Fraction(d["weight"]) for d in decisions}, DECISIONS)
        sources = {s["id"]: s for s in self.ledger["evidence"]}
        tree, lines = nodes(self.ledger), self.plan["lines"]
        families = {}
        for item in decisions:
            state = tree[item["atom"]]["routes"][ROUTE]
            self.assertEqual((state["status"], state["remaining_condition"]), ("complete", ""))
            kinds = [sources[r["source"]]["kind"] for r in state["closure_evidence"]]
            self.assertIn("proof_note", kinds)
            self.assertIn("scope_review", kinds)
            for key in ("H1", "H2", "H7", "H8", "H9", "H10", "H11"):
                self.assertIn(lines[key], state["hypothesis_checks"])
            for number in range(1, 10):
                self.assertIn(lines[f"X{number}"], state["excluded_claims"])
            for phrase in ("C17 for this spin is an input", "Attribution. ", "The external center background is trivial"):
                self.assertTrue(any(phrase in t for t in state["hypothesis_checks"]), phrase)
            self.assertTrue(any("A = -s_1/tau_1" in t for t in state["excluded_claims"]))
            families[item["atom"]] = ({p["family"] for p in item["authors"]},
                                      {r["reviewer"]["family"] for r in item["scope_reviews"]})
        both = {"OpenAI", "Anthropic Claude"}
        self.assertEqual(families, {"C18": (both, both), "C14.2": (both, both),
                                    "B09": ({"Anthropic Claude"}, both)})
        text = " ".join(tree["B09"]["routes"][ROUTE]["hypothesis_checks"])
        self.assertIn("Two agents of another family, OpenAI Codex, also accept the gate.", text)
        for item in decisions:
            self.assertIn("not external refereeing", item["attribution"])
            self.assertEqual(sources[item["cross_family_reading"]]["kind"], "scope_review")
        common = [s for s in sources.values() if s["path"].endswith("overlap_antiperiodic_common_dec25.md")]
        self.assertEqual([s["blob_sha"] for s in common], ["7b906167516995dad0b39bbe0d74309ae5ea4eb4"])
        # C14 closes by its conjunction and earns no second credit.
        self.assertEqual(tree["C14"]["routes"][ROUTE]["status"], "complete")
        self.assertEqual({p["routes"][ROUTE]["status"] for p in tree["C14"]["credit_parts"]}, {"complete"})
        self.assertEqual(self.after["refined_milestones"]["C14"]["route_credit"][ROUTE], tree["C14"]["weight"])
        changed = {k for k, n in tree.items()
                   if n["routes"][ROUTE]["status"] != nodes(self.neutral)[k]["routes"][ROUTE]["status"]}
        self.assertEqual(changed, {"C18", "C14.2", "C14", "B09"})

    def test_reject_ledger_substitutions(self):
        def weight(row, bad):
            row["C14.2"]["credit_units"] += 1

        def other_route(row, bad):
            row["C16"]["routes"]["wilson_majorana"]["closure_note"] += " "

        def other_status(row, bad):
            row["C18"]["routes"]["wilson_majorana"]["status"] = "complete"

        def missing_line(row, bad):
            row["A07"]["routes"][ROUTE]["hypothesis_checks"].remove(self.plan["lines"]["H2"])

        def missing_exclusion(row, bad):
            row["B09"]["routes"][ROUTE]["excluded_claims"].pop()

        def old_wording(row, bad):
            row["B02"]["routes"][ROUTE]["closure_note"] = nodes(self.old)["B02"]["routes"][ROUTE]["closure_note"]

        def blob(row, bad):
            next(s for s in bad["evidence"] if s["path"].endswith("common_dec25.md"))["blob_sha"] = "a" * 40

        def extra_award(row, bad):
            row["D10.2"]["routes"][ROUTE]["status"] = "complete"

        def explicit_grade(row, bad):
            row["D01.2"]["routes"][ROUTE]["grade"] = Fraction(3, 4)

        def family(row, bad):
            bad["scoring_revision"]["proof_decisions"][2]["scope_reviews"][0]["reviewer"]["family"] = "OpenAI"

        def stage(row, bad):
            bad["scoring_revision"]["stages"][1]["route_scores_rational"][ROUTE]["numerator"] += 1

        def receipt(row, bad):
            bad["scoring_revision"]["implementation_review"] = self.before["scoring_revision"]["implementation_review"]

        def clause(row, bad):
            row["A01"]["acceptance"].pop()

        for change in (weight, other_route, other_status, missing_line, missing_exclusion, old_wording, blob, extra_award,
                       explicit_grade, family, stage, receipt, clause):
            bad = copy.deepcopy(self.ledger)
            change(nodes(bad), bad)
            with self.subTest(change=change.__name__):
                self.assertTrue(self.check(bad))

    def test_reject_changes_of_the_plan(self):
        """The plan is pinned. Its content is also checked, in case someone changes the pin with it."""
        def loss(plan):
            plan["texts"][5]["old"] += "x"

        def count(plan):
            plan["texts"][5]["count"] += 1

        def record(plan):
            plan["records"].pop()

        def word(plan):
            plan["records"][3]["transfer_check"] += " The thermal seam stays."

        def predecessor(plan):
            plan["previous_ledger_blob"] = "a" * 40

        def award(plan):
            plan["decisions"].append(dict(plan["decisions"][0], atom="C17"))

        def parent(plan):
            plan["decisions"][1]["conjunction"]["parent"] = "D01"

        def evidence(plan):
            plan["records"][0]["dropped_evidence"] = ["a" * 40 + ":missing.md"]

        with self.assertRaises(ValueError), patch.object(manager, "SPIN_PLAN", "a" * 40):
            manager.overlap_spin_ledger(candidate=self.candidate)
        for change in (loss, count, record, word, predecessor, award, parent, evidence):
            plan = copy.deepcopy(self.plan)
            change(plan)
            with self.subTest(change=change.__name__), patch.object(manager, "spin_plan", lambda: copy.deepcopy(plan)), \
                    self.assertRaises(ValueError):
                manager.overlap_spin_ledger(candidate=self.candidate)

        def hypothesis(plan):
            plan["records"][10]["hypotheses"].remove("H2")

        def exclusion(plan):
            plan["records"][10]["exclusions"].remove("X1")

        def source(plan):
            plan["packets"]["pr843"]["sources"]["spin_common"]["blob_sha"] = "33464e872f207efac664b8dc094f0fded2a65417"

        for change, message in ((hypothesis, "missing hypothesis line"), (exclusion, "missing hypothesis line"),
                                (source, "reviewed evidence changed")):
            plan = copy.deepcopy(self.plan)
            change(plan)
            with self.subTest(change=change.__name__), patch.object(manager, "spin_plan", lambda: copy.deepcopy(plan)):
                forged = manager.overlap_spin_ledger(candidate=self.candidate)
                self.assertIn(message, " ".join(self.check(forged)))

    def test_corrected_domains_and_words(self):
        """The scope corrections of the first reading of this candidate by another model family."""
        tree = nodes(self.ledger)
        domain = lambda name: tree[name]["routes"][ROUTE]["hypothesis_checks"][1]
        for phrase in ("multiples of six", "0 <= m_N <= 1", "beta_N = 4 log N / K with one fixed K>0", "O(a^2 log N)",
                       "O(a log N)", "O(a (log N)^2)"):
            self.assertIn(phrase, domain("E05"))
        for name in ("E14", "E14.2"):
            self.assertIn("0 <= m <= 1 and beta>0 with g^2 = 4/beta", domain(name))
            self.assertIn("continuous free symbol and not a momentum of this lattice", domain(name))
        self.assertIn("m/a tends to infinity", domain("E14.1"))
        self.assertIn("says nothing on E14.2", domain("E14.1"))
        for name in ("C05", "C06", "C10"):
            self.assertIn("at each finite cutoff", domain(name))
            self.assertIn("(|m-3|+|m-1|)/2", domain(name))
        for name in ("D02", "D02.1"):
            note = tree[name]["routes"][ROUTE]["closure_note"]
            self.assertNotIn("very ordinary surplus", note)
            self.assertIn("birth columns included", note)
            self.assertIn("shared birth noise stays", note)
        source = " ".join((NOTES / "overlap_mixed_expanding_dec25.md").read_text().split())
        self.assertIn("For $h=1$ throughout there is no birth", source)
        self.assertIn("blocks with disjoint fine supports, including the supports of their shared birth columns", source)

    def test_nothing_is_published_before_the_merge(self):
        """The candidate path of the time before the merge still refuses to publish."""
        change = patch.object(manager, "SPIN_MAIN", None)
        change.start()
        self.addCleanup(change.stop)
        with self.assertRaisesRegex(ValueError, "SPIN_MAIN is not set"):
            manager.overlap_spin_ledger()
        local = manager.overlap_spin_ledger(candidate=True, receipt=False)
        after = json.loads(manager.exact_json(manager.assess(local)), parse_float=Fraction)
        self.assertIn("local candidate", " ".join(manager.validate(local)))
        disguised = copy.deepcopy(local)
        disguised["scoring_revision"].pop("publication")
        self.assertTrue(manager.validate(disguised))
        self.assertEqual(after["assessment_state"], "proposed")
        self.assertIn("not published", after["local_candidate"]["state"])
        today = after["local_candidate"]["main_only_route_scores_before_the_merge_rational"]
        self.assertEqual(today[ROUTE], {"numerator": 0, "denominator": 1})
        waiting = {s["pull_request"] for s in local["evidence"] if s["availability"] == "expected_main"}
        self.assertEqual(waiting, {845, 854})
        for name in ("README.md", "catalog.md"):
            self.assertIn("**Local candidate, not published.**", manager.products(local)[name])
        with self.assertRaises(coord.Invalid):
            coord.validate_overlap_spin_assessment(after, set((*OTHERS, ROUTE)))
        base = self.plan["base_main"]["commit"]
        if self.has_commit(base):
            with self.assertRaisesRegex(ValueError, "not an ancestor"):
                pins.archive_spin_sources(self.plan, base)

    def test_only_a_plain_literal_receipt_can_change_the_reviewed_program(self):
        receipt = {k: "fixture" for k in ("path", "commit", "blob_sha", "candidate", "reviewer")}
        as_match = lambda line: re.fullmatch(r"(.+)", line)
        self.assertEqual(pins.spin_receipt_assignment(as_match(repr(receipt))), "SPIN_CODE_REVIEW = None")
        for text in ("{}", repr({**receipt, "additional": "field"}), repr({**receipt, "candidate": 1}),
                     repr(receipt).replace("'fixture'", "str(1)", 1)):
            with self.assertRaises(ValueError):
                pins.spin_receipt_assignment(as_match(text))

    def test_a_receipt_needs_its_pinned_reviewer(self):
        if manager.SPIN_CODE_REVIEW is not None:
            # The immutable receipt remains a live check of the archived exact
            # program bytes. Read/verify the original signed review from the
            # original repository paths, then compare all four old programs.
            reviewed = pins.verify_review(manager.SPIN_CODE_REVIEW, spin=True)
            with patch.object(pins, "ROOT", FINAL / "programs"):
                pins.verify_spin_programs(reviewed)
            historical = runpy.run_path(str(HERE / "partial_grade_published_pin.py"))
            historical["verify_frozen_predecessor"](root=ROOT)
            return
        self.assertNotIn("implementation_review", self.ledger["scoring_revision"])
        self.assertEqual(self.ledger["scoring_revision"]["review_status"], "pending")
        prior = manager.MIXED_CODE_REVIEW
        for record in (prior, dict(prior, path=pins.SPIN_REVIEW_PATH)):
            with self.assertRaises(ValueError):
                pins.verify_review(record, spin=True)
            with patch.object(manager, "SPIN_CODE_REVIEW", record):
                self.assertTrue(self.check(manager.overlap_spin_ledger(candidate=self.candidate)))

    @staticmethod
    def has_commit(commit):
        return not subprocess.run(["git", "-C", str(ROOT), "cat-file", "-e", commit + "^{commit}"],
                                  capture_output=True).returncode

    def rehearsal(self):
        """A temporary tree in which the current commit, which has every packet, plays the part of main."""
        if not all(self.has_commit(p["commit"]) for p in self.plan["packets"].values()):
            self.skipTest("the packet commits are not in this checkout")
        commit = subprocess.check_output(["git", "-C", str(ROOT), "rev-parse", "HEAD"], text=True).strip()
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        root = Path(temporary.name).resolve()
        folder = root / "n1/milestones"
        folder.mkdir(parents=True)
        for name in ("coordination", "n1/research"):
            (root / name).symlink_to(ROOT / name, target_is_directory=True)
        for item in HERE.iterdir():
            if item.name not in ("ledger.json", "assessment.json", "published_pin.py", "overlap_spin_sources_pin_1_12.json"):
                (folder / item.name).symlink_to(item, target_is_directory=item.is_dir())
        shutil.copy(HERE / "published_pin.py", folder)
        pin = pins.archive_spin_sources(self.plan, commit)
        (folder / "overlap_spin_sources_pin_1_12.json").write_text(json.dumps(pin))
        tree = subprocess.check_output(["git", "-C", str(ROOT), "rev-parse", commit + "^{tree}"], text=True).strip()
        for target, name, value in ((manager, "HERE", folder), (manager, "SPIN_MAIN", {"commit": commit, "tree": tree}),
                                    (manager, "SPIN_CODE_REVIEW", None), (coord, "ROOT", root)):
            change = patch.object(target, name, value)
            change.start()
            self.addCleanup(change.stop)
        ledger = manager.overlap_spin_ledger()
        (folder / "ledger.json").write_text(manager.exact_json(ledger) + "\n")
        raw = (manager.exact_json(manager.assess(ledger)) + "\n").encode()
        (folder / "assessment.json").write_bytes(raw)
        return folder, ledger, raw, pin

    def test_rehearsal_of_the_published_path(self):
        folder, ledger, raw, pin = self.rehearsal()
        after = json.loads(raw, parse_float=Fraction)
        self.assertEqual(manager.validate(ledger), [])
        self.assertNotIn("local_candidate", after)
        self.assertNotIn("publication", ledger["scoring_revision"])
        self.assertEqual({s["availability"] for s in ledger["evidence"]}, {"assessed_main", "open_pull_request"})
        self.assertEqual(after["main_only_route_scores"][ROUTE], Fraction("79.7"))
        with self.assertRaisesRegex(ValueError, "there is no candidate"):
            manager.overlap_spin_ledger(candidate=True)
        for change in ("tree", "ancestry", "commit"):
            bad = copy.deepcopy(pin)
            if change == "tree":
                bad["trees"]["n1/milestones"] = bad["trees"]["n1"]
            elif change == "ancestry":
                bad["ancestry"] = []
            else:
                bad["commit"] = bad["ancestry"][0]
            (folder / "overlap_spin_sources_pin_1_12.json").write_text(json.dumps(bad))
            with self.subTest(change=change):
                self.assertTrue(manager.validate(ledger))

    def receipt(self, folder, ledger, raw, change=""):
        """Archive an invented candidate and review, both built from Git objects made here."""
        reader, author = "A. Reader (test family)", self.plan["implementation_author"]
        if change == "author":
            reader = author
        root = folder.parents[1]
        source = (HERE / "published_pin.py").read_text()
        unset = re.sub(r"^SPIN_REVIEWER = .*$", "SPIN_REVIEWER = None", source, count=1, flags=re.M)
        text = {p: (ROOT / p).read_bytes() for p in pins.SPIN_REVIEWED}
        text["n1/milestones/published_pin.py"] = unset.encode()
        text["n1/milestones/manage.py"] = re.sub(r"^SPIN_CODE_REVIEW = \{[^{}]*\}$", "SPIN_CODE_REVIEW = None", text[
            "n1/milestones/manage.py"].decode(), count=1, flags=re.M).encode()
        text["n1/milestones/ledger.json"] = (manager.exact_json(ledger) + "\n").encode()
        text["n1/milestones/assessment.json"] = raw
        text[pins.SPIN_SOURCES_PIN] = (folder / "overlap_spin_sources_pin_1_12.json").read_bytes()
        if change in ("plan", "ledger", "assessment", "program"):
            path = {"plan": "n1/milestones/overlap_spin_1_12.json", "ledger": "n1/milestones/ledger.json",
                    "assessment": "n1/milestones/assessment.json", "program": "coordination/manage.py"}[change]
            text[path] += b" "
        name = lambda kind, data: hashlib.sha1(kind + b" %d\0" % len(data) + data).hexdigest()

        def tree(rows):
            return b"".join(mode + b" " + key.encode() + b"\0" + bytes.fromhex(sha) for key, (mode, sha) in sorted(rows.items()))

        def commit(files, parent, extra=None):
            rows = {folder: {} for folder in pins.SPIN_FOLDERS}
            for path, data in files.items():
                place, _, file = path.rpartition("/")
                rows[place][file] = b"100644", name(b"blob", data)
            rows[""]["AGENTS.md"] = b"100644", name(b"blob", b"rules")
            rows["n1"]["research"] = b"40000", name(b"tree", b"")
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
        stated = {"candidate": candidate, "tree": name(b"tree", trees[""]), "decision": "ACCEPT"}
        if change == "reject":
            stated["decision"] = "REJECT"
        if change == "tree":
            stated["tree"] = "a" * 40
        lines = ["# Review", "", "Reviewer: " + reader, "Candidate: " + stated["candidate"],
                 "Candidate tree: " + stated["tree"], "Decision: " + stated["decision"], ""]
        lines += [f"- `{p}` " + name(b"blob", d) for p, d in text.items()]
        if change == "two decisions":
            lines.append("Decision: REJECT")
        if change == "no decision":
            lines.remove("Decision: ACCEPT")
        if change == "missing blob":
            lines.pop()
        review = ("\n".join(lines) + "\n").encode()
        later = dict(text, **{pins.SPIN_REVIEW_PATH: review})
        if change == "code after":
            later["n1/milestones/manage.py"] += b" "
        parent = name(b"commit", commit(text, "", extra="n1")[0]) if change == "unrelated" else candidate
        places = {"extra root": "", "extra file": "n1/milestones", "extra coordination": "coordination"}
        second, after = commit(later, parent, extra=places.get(change))
        encode = lambda data: base64.b64encode(data).decode()
        pin = {"commit": encode(second), "trees": [encode(after[k]) for k in ("", "n1", "n1/milestones")],
               "reading": {side: {"commit": encode(c), "trees": {k: encode(v) for k, v in t.items()}}
                           for side, (c, t) in (("candidate", (first, trees)), ("review", (second, after)))}}
        (root / pins.SPIN_REVIEW_PATH).unlink(missing_ok=True)
        (root / pins.SPIN_REVIEW_PIN).unlink(missing_ok=True)
        (root / pins.SPIN_REVIEW_PATH).write_bytes(review)
        (root / pins.SPIN_REVIEW_PIN).write_text(json.dumps(pin))
        (folder / "published_pin.py").write_text(unset.replace("SPIN_REVIEWER = None", f"SPIN_REVIEWER = {reader!r}", 1))
        return {"path": pins.SPIN_REVIEW_PATH, "commit": name(b"commit", second), "blob_sha": name(b"blob", review),
                "candidate": candidate, "reviewer": reader}

    def test_a_receipt_binds_the_exact_candidate(self):
        folder, ledger, raw, pin = self.rehearsal()
        routes = set((*OTHERS, ROUTE))

        def run(change=""):
            with patch.object(manager, "SPIN_CODE_REVIEW", self.receipt(folder, ledger, raw, change)):
                final = manager.overlap_spin_ledger()
                (folder / "ledger.json").write_text(manager.exact_json(final) + "\n")
                after = json.loads(manager.exact_json(manager.assess(final)), parse_float=Fraction)
                try:
                    coord.validate_overlap_spin_assessment(after, routes)
                    second = []
                except coord.Invalid as exc:
                    second = [str(exc)]
                return after, manager.validate(final), manager.spin_reviewed_programs(), second

        after, errors, programs, second = run()
        self.assertEqual((errors, programs, second), ([], [], []))
        self.assertEqual(after["assessment_state"], "reviewed")
        self.assertEqual(after["route_scores"][ROUTE], Fraction("79.7"))
        messages = {
            "reject": "one decision ACCEPT", "two decisions": "one decision ACCEPT", "no decision": "one decision ACCEPT",
            "tree": "one decision ACCEPT", "missing blob": "reviewed blob", "author": "author cannot review",
            "unrelated": "reviewer or candidate disagrees", "extra root": "more than the review",
            "extra file": "more than the review", "extra coordination": "more than the review",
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
        # Once a receipt is present, scientific diagnostics must still identify the affected record.
        with patch.object(manager, "SPIN_CODE_REVIEW", self.receipt(folder, ledger, raw)):
            for kind, message in (("hypothesis", "missing hypothesis line"), ("count", "leaf counts disagree")):
                altered = copy.deepcopy(self.plan)
                if kind == "hypothesis":
                    altered["records"][10]["hypotheses"].remove("H2")
                else:
                    altered["retention_reviews"][1]["leaves"]["D"]["complete"] += 1
                with self.subTest(kind=kind), patch.object(manager, "spin_plan", lambda: copy.deepcopy(altered)):
                    self.assertIn(message, " ".join(manager.validate(manager.overlap_spin_ledger())))
        # A later change of a program is seen although the receipt is still valid.
        (folder / "manage.py").unlink()
        (folder / "manage.py").write_text((HERE / "manage.py").read_text() + "\n")
        _, errors, programs, second = run()
        self.assertEqual((errors, second), ([], []))
        self.assertIn("not the reviewed one: n1/milestones/manage.py", " ".join(programs))

    def test_coordination_recounts_the_assessment(self):
        folder, ledger, raw, pin = self.rehearsal()
        after, routes = json.loads(raw, parse_float=Fraction), set((*OTHERS, ROUTE))
        self.assertEqual(coord.validate_overlap_spin_assessment(after, routes), self.before)
        self.assertEqual(coord.validate_spectral_sources_assessment(self.before, routes),
                         read(HERE / "history/map_1_10_0/assessment.json"))

        def total(bad):
            bad["route_scores"][ROUTE] += Fraction(1, 10)

        def parent(bad):
            bad["refined_milestones"]["C14"]["parent_route_statuses"][ROUTE] = "partial"

        def stage(bad):
            bad["scoring_revision"]["stages"][1]["cross_route_coverage_rational"]["numerator"] += 1

        def count(bad):
            bad["atomic_status_counts"][ROUTE]["complete"] += 1

        def other(bad):
            bad["categories"][2]["scores"]["wilson_majorana"] += 1

        def audit(bad):
            bad["direct_evidence_audit"]["live"][ROUTE]["no_proof_note"]["atoms"].append("A01")

        def state(bad):
            bad["assessment_state"] = "reviewed"

        for change in (total, parent, stage, count, other, audit, state):
            bad = copy.deepcopy(after)
            change(bad)
            with self.subTest(change=change.__name__), self.assertRaises(coord.Invalid):
                coord.validate_overlap_spin_assessment(bad, routes)
        for name, change in (
                ("other route", lambda row: row["C16"]["routes"]["wilson_majorana"].update(closure_note="")),
                ("weight", lambda row: row["C14.2"].update(credit_units=9)),
                ("spin", lambda row: row["A07"]["routes"][ROUTE]["hypothesis_checks"].remove(self.plan["lines"]["H2"])),
                ("exclusion", lambda row: row["B09"]["routes"][ROUTE]["excluded_claims"].pop()),
                ("award", lambda row: row["D10.2"]["routes"][ROUTE].update(status="complete"))):
            bad = copy.deepcopy(ledger)
            change(nodes(bad))
            (folder / "ledger.json").write_text(manager.exact_json(bad))
            with self.subTest(ledger=name), self.assertRaises(coord.Invalid):
                coord.validate_overlap_spin_assessment(after, routes)

    def test_coordination_accepts_and_renders_the_snapshot(self):
        folder, ledger, raw, pin = self.rehearsal()
        after = json.loads(raw, parse_float=Fraction)
        project, tasks = read(BEFORE / "project.json"), read(ROOT / "coordination/tasks.json")
        main = manager.SPIN_MAIN["commit"]
        project["milestone_source"].update(
            pending_pins=["commit", "pull_request"], commit=coord.PLACEHOLDER_COMMIT, pull_request=0,
            assessment_blob=manager.git_blob(raw), proof_commit=main, assessed_main=main)
        coord.validate(project, after, tasks, raw)
        report = coord.render(project, after, tasks)
        for snippet in ("overlap_spin_1_12.md", "overlap_spin_scope_1_12.md", "103 atomic gates", "C18, C14.2, B09",
                        "79.7/100", "New spin, no new decision", "Two agents of another family, OpenAI Codex, also accept the gate",
                        "overlap_spin_criterion_dec25.md",
                        "overlap_ap_scope_dec25.md", "overlap_antiperiodic_scope_radius_dec25.md"):
            self.assertIn(snippet, report)
        with self.assertRaises(coord.Invalid):
            coord.validate(project, after, tasks, raw, published=True)


if __name__ == "__main__":
    unittest.main(verbosity=2)
