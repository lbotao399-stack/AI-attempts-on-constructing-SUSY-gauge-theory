"""Check occupied-source pins, review coverage and independent failure modes."""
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
V = runpy.run_path(str(HERE / "verify.py"))
READ = V["read_inputs"]
ROSTER = "PINNED_AUDIT.json"
NAME = "XuGap.OriginalMeasure.Occupied.every_occupied_stage"


def blob(path):
    return subprocess.check_output(["git", "hash-object", "--no-filters", str(path)],
                                   cwd=HERE, text=True).strip()


class Inventory(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.inventory = json.loads((HERE / ROSTER).read_bytes())

    def test_checked_in_inventory(self):
        _, sources = READ()
        self.assertEqual((len(sources), sum(len(names) for _, names in sources.values())),
                         (250, 1441))
        self.assertIn(NAME, sources["OccupiedLaws.lean"][1])

    def test_each_theorem_printed_once(self):
        ns = "XuGap.OriginalMeasure.Occupied."
        for row in self.inventory:
            text = (HERE / row["file"]).read_text()
            names = re.findall(r"^(?:theorem|lemma) (\S+)", text, re.M)
            printed = re.findall(r"^#print axioms (\S+)$", text, re.M)
            self.assertEqual(sorted(ns + name for name in names), row["theorems"], row["file"])
            self.assertEqual(sorted(printed), row["theorems"], row["file"])
            self.assertEqual(len(set(printed)), len(printed))

    def test_exact_review_coverage(self):
        reviews = sorted(HERE.glob("*_review.md"))
        self.assertEqual(len(reviews), 12)
        expected = {r["file"]: (r["blob"], len(r["theorems"])) for r in self.inventory}
        got = {}
        for review in reviews:
            data = review.read_text()
            self.assertIn("ACCEPT", data)
            rows = re.findall(r"^\| ([A-Za-z0-9]+) \| ([0-9a-f]{40}) \| ([0-9]+) \|", data, re.M)
            self.assertTrue(rows, review.name)
            for module, sha, n in rows:
                name = module + ".lean"
                self.assertNotIn(name, got)
                got[name] = sha, int(n)
        self.assertEqual(got, expected)

    def test_previous_checker(self):
        with patch.dict(READ.__globals__, VERIFIER="0" * 40):
            with self.assertRaisesRegex(ValueError, "Changed prior checker"):
                READ()

    def test_changed_roster(self):
        with patch.dict(READ.__globals__, PINS="0" * 40):
            with self.assertRaisesRegex(ValueError, "Changed bytes"):
                READ()

    def test_forward_import(self):
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp)
            for row in self.inventory:
                shutil.copyfile(HERE / row["file"], p / row["file"])
            (p / ROSTER).write_text(json.dumps(self.inventory[::-1]))
            with patch.dict(READ.__globals__, HERE=p, PINS=blob(p / ROSTER)):
                with self.assertRaisesRegex(ValueError, "forward import"):
                    READ()

    def test_missing_module(self):
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp)
            shutil.copyfile(HERE / ROSTER, p / ROSTER)
            with patch.dict(READ.__globals__, HERE=p):
                with self.assertRaisesRegex(ValueError, "module inventory"):
                    READ()

    def test_changed_sign(self):
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp)
            shutil.copyfile(HERE / ROSTER, p / ROSTER)
            for row in self.inventory:
                shutil.copyfile(HERE / row["file"], p / row["file"])
            f = p / "PhysicalIntegral.lean"
            f.write_text(f.read_text().replace("Complex.I ^ q.degree", "-(Complex.I ^ q.degree)"))
            self.assertNotEqual(f.read_bytes(), (HERE / f.name).read_bytes())
            with patch.dict(READ.__globals__, HERE=p):
                with self.assertRaisesRegex(ValueError, "Changed bytes in PhysicalIntegral"):
                    READ()

    def test_replaced_name_same_count(self):
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp)
            for row in self.inventory:
                shutil.copyfile(HERE / row["file"], p / row["file"])
            rows = json.loads((HERE / ROSTER).read_bytes())
            rows[0]["theorems"][0] += "_other"
            (p / ROSTER).write_text(json.dumps(rows))
            with patch.dict(READ.__globals__, HERE=p, PINS=blob(p / ROSTER)):
                with self.assertRaisesRegex(ValueError, "theorem inventory"):
                    READ()

    def test_scope_count(self):
        with patch.dict(READ.__globals__, TOTAL=(135, 689)):
            with self.assertRaisesRegex(ValueError, "Occupied-source inventory"):
                READ()


if __name__ == "__main__":
    unittest.main()
