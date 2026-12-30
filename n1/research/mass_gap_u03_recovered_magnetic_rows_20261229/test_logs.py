"""Mutation checks on axiom log parsing. No Lean toolchain or network needed."""
from pathlib import Path
import runpy
import tempfile
import unittest


HERE = Path(__file__).resolve().parent
AUDIT = runpy.run_path(str(HERE/"audit_replay.py"))["read_log"]
DRIVER = runpy.run_path(str(HERE/"verify.py"))["audit_reports"]
OK = "'Outer.good' depends on axioms: [propext, Classical.choice,\n Quot.sound]"
NONE = "'Outer.empty' does not depend on any axioms"


class LogTests(unittest.TestCase):
    def setUp(self):
        d = tempfile.TemporaryDirectory()
        self.addCleanup(d.cleanup)
        self.tmp = Path(d.name)
        (self.tmp/"reports").mkdir()

    def test_normal_and_wrapped(self):
        text = NONE + "\n" + OK
        want = ["Outer.good", "Outer.empty"]
        DRIVER(self.tmp, {}, "Example", want, text)
        read = AUDIT(text, "Example", want, True)
        self.assertEqual(read["Outer.empty"], [])
        self.assertEqual(set(read["Outer.good"]), {"propext", "Quot.sound", "Classical.choice"})

    def test_mutations(self):
        for text in ("", NONE, OK + "\n" + OK, OK + "\n" + NONE,
                     OK.replace("propext", "sorryAx"), OK + "\nwarning: declaration",
                     OK.replace("Outer", "Counterfeit"), OK + "\nTry this: abel_nf"):
            with self.subTest(text=text):
                want = ["Outer.good"]
                with self.assertRaises(ValueError):
                    DRIVER(self.tmp, {}, "Example", want, text)
                with self.assertRaises(ValueError):
                    AUDIT(text, "Example", want, True)

    def test_strict_local_names(self):
        for name in ("Recovered.Conclusion", "PublicCheck"):
            for text in (OK.replace("propext", "Quot.sound"), "Prefix." + OK,
                         OK.replace("Outer", "Prefix.Outer")):
                with self.subTest(module=name, text=text), self.assertRaises(ValueError):
                    DRIVER(self.tmp, {}, name, ["Outer.good"], text)

    def test_namespace_disambiguation(self):
        text = OK + "\n" + OK.replace("Outer.", "Second.")
        self.assertEqual(len(AUDIT(text, "Example", ["good", "Second.good"], False)), 2)
        with self.assertRaises(ValueError):
            AUDIT(text, "Example", ["good"], False)
        with self.assertRaises(ValueError):
            AUDIT(OK, "Example", ["good"], True)
        with self.assertRaises(ValueError):
            AUDIT(OK.replace("propext", "Quot.sound"), "Example", ["good"], False)


if __name__ == "__main__":
    unittest.main()
