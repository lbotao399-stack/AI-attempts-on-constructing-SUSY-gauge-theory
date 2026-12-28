"""Mutation checks for the finite-measure replay. Run with python3 -I -B."""
import json
from pathlib import Path
import re
import runpy
import tempfile
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
V = runpy.run_path(str(HERE / "verify.py"))
READ = V["read_inputs"]
REPORTS = V["reports"]
P = "'XuGap.OriginalMeasure.probe'"
NAME = P[1:-1]
GOOD = f"{P} depends on axioms: [propext,\n Classical.choice, Quot.sound]\n"


class OutputTests(unittest.TestCase):
    def test_wrapped_standard_axioms(self):
        REPORTS(GOOD, {NAME})

    def test_no_axioms(self):
        REPORTS(f"{P} does not depend on any axioms", {NAME})

    def test_different_name_with_same_count(self):
        with self.assertRaises(ValueError):
            REPORTS(GOOD, {NAME + "_other"})

    def test_missing(self):
        with self.assertRaises(ValueError):
            REPORTS("", {NAME})

    def test_duplicate(self):
        with self.assertRaises(ValueError):
            REPORTS(GOOD * 2, {NAME})

    def test_injected_axiom(self):
        for bad in ("sorryAx", "Lean.ofReduceBool", "XuGap.unproved"):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                REPORTS(GOOD.replace("propext", bad), {NAME})

    def test_unexpected_output(self):
        with self.assertRaises(ValueError):
            REPORTS("warning: unexpected declaration\n" + GOOD, {NAME})


class SourceTests(unittest.TestCase):
    def test_review_partition(self):
        inventory = json.loads((HERE / "PINNED_AUDIT.json").read_bytes())
        expected = {r["file"]: (r["blob"], len(r["theorems"])) for r in inventory}
        found = {}
        patterns = sorted(HERE.glob("*_review.md"))
        self.assertEqual(len(patterns), 9)
        for receipt in patterns:
            rows = re.findall(r"^\| ([A-Za-z0-9]+) \| ([0-9a-f]{40}) \| ([0-9]+) \|",
                              receipt.read_text(), re.MULTILINE)
            self.assertTrue(rows, receipt.name)
            for stem, blob, count in rows:
                key = stem + ".lean"
                self.assertNotIn(key, found)
                found[key] = blob, int(count)
        self.assertEqual(found, expected)

    def test_positive_control(self):
        inputs = READ()
        self.assertEqual(len(inputs), 115)
        self.assertEqual(sum(len(ns) for _, ns in inputs.values()), 751)
        self.assertIn("XuGap.OriginalMeasure.every_finite_stage", inputs["FiniteMeasure.lean"][1])

    def test_mutated_body(self):
        path = HERE / "AllMassSign.lean"
        with tempfile.TemporaryDirectory() as tmp:
            alt = Path(tmp) / path.name
            alt.write_text(path.read_text().replace("(-1:ℂ)^j", "(1:ℂ)^j"))
            self.assertNotEqual(path.read_bytes(), alt.read_bytes())
            record = next(x for x in json.loads((HERE / "PINNED_AUDIT.json").read_bytes())
                          if x["file"] == path.name)
            with self.assertRaises(ValueError):
                V["pinned"](alt, record["blob"])

    def test_wrong_u01_provenance(self):
        with patch.dict(READ.__globals__, PRIOR_PINS="0" * 40):
            with self.assertRaisesRegex(ValueError, "Changed bytes"):
                READ()

    def test_inventory_pin(self):
        with patch.dict(READ.__globals__, PINS="0" * 40):
            with self.assertRaisesRegex(ValueError, "Changed bytes"):
                READ()

    def test_missing_module(self):
        with tempfile.TemporaryDirectory() as tmp:
            (Path(tmp) / "PINNED_AUDIT.json").write_bytes((HERE / "PINNED_AUDIT.json").read_bytes())
            with patch.dict(READ.__globals__, HERE=Path(tmp)):
                with self.assertRaisesRegex(ValueError, "module inventory"):
                    READ()


if __name__ == "__main__":
    unittest.main()
