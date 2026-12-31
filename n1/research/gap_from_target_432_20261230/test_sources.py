"""Regression tests for exact duplicate source handling; no Lean build."""
import ast
import hashlib
import sys
import tempfile
import unittest
from pathlib import Path


class SourcesTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        self.here = self.root / "here"
        self.gap = self.root / "gap"
        self.target = self.root / "target"
        for p in (self.here / "merged", self.gap, self.target / "donors"):
            p.mkdir(parents=True)
        self.manifest = self.here / "merged/SOURCES.tsv"
        self.manifest.write_text("module\tpath1\tsha1\tpath2\tsha2\n")
        # The verifier intentionally calls main at module load. Execute only
        # its actual source discovery functions, with isolated fixture paths.
        path = Path(__file__).with_name("verify.py")
        module = ast.parse(path.read_text(), filename=str(path))
        definitions = [n for n in module.body if isinstance(n, ast.FunctionDef)
                       and n.name in {"fail", "modules", "sources"}]
        namespace = {"HERE": self.here, "GAP": self.gap, "TARGET": self.target,
                     "OTHER": {}, "hashlib": hashlib, "sys": sys}
        exec(compile(ast.Module(body=definitions, type_ignores=[]), str(path), "exec"), namespace)
        self.sources = namespace["sources"]

    def write(self, root, module, text):
        path = root.joinpath(*module.split(".")).with_suffix(".lean")
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)
        return path

    def test_identical_duplicate_keeps_first(self):
        first = self.write(self.gap, "D4Bridge.TestComplete", "def x := 1\n")
        self.write(self.target / "donors", "D4Bridge.TestComplete", "def x := 1\n")
        self.assertEqual(self.sources()["D4Bridge.TestComplete"], first)

    def test_divergent_duplicate_fails(self):
        self.write(self.gap, "D4Bridge.TestSeries", "def x := 1\n")
        self.write(self.target / "donors", "D4Bridge.TestSeries", "def x := 2\n")
        with self.assertRaisesRegex(SystemExit, "two sources for D4Bridge.TestSeries"):
            self.sources()

    def test_merged_pin_override_stays_enforced(self):
        a = self.write(self.gap, "M", "def x := 1\n")
        b = self.write(self.target, "M", "def x := 2\n")
        merged = self.write(self.here / "merged", "M", "def x := 3\n")
        def row(path):
            return str(path.relative_to(self.root)) + "\t" + hashlib.sha256(path.read_bytes()).hexdigest()
        self.manifest.write_text("module\tpath1\tsha1\tpath2\tsha2\nM\t" + row(a) + "\t" + row(b) + "\n")
        self.assertEqual(self.sources()["M"], merged)
        a.write_text("def x := 0\n")
        with self.assertRaisesRegex(SystemExit, "has changed since it was merged"):
            self.sources()


if __name__ == "__main__":
    unittest.main()
