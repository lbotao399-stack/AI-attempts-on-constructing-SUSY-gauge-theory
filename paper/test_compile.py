"""Negative controls for the two short compiler commands. No Lean installation required."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

FORMAL = Path(__file__).resolve().parents[1] / "formal"


class Compiler(unittest.TestCase):
    def setUp(self):
        work = tempfile.TemporaryDirectory(prefix="Lean check ")
        self.addCleanup(work.cleanup)
        self.root = Path(work.name)
        self.bin = self.root / "elan/bin"
        self.bin.mkdir(parents=True)
        self.output = self.root / "project/.lake/build/lib/lean/A/B.olean"
        self.output.parent.mkdir(parents=True)
        self.output.write_text("old")
        source = self.root / "project/A/B.lean"
        source.parent.mkdir()
        source.write_text("def exampleValue : Nat := 1\n")
        self.program("lake", 'if [ "$1" = env ]; then echo .; exit 0; fi\nexit 17')

    def program(self, name, command):
        path = self.bin / name
        path.write_text("#!/bin/sh\n" + command + "\n")
        path.chmod(0o700)

    def invoke(self, script, **extra):
        return subprocess.run(["sh", FORMAL / script, self.root, "A.B"],
                              env=dict(os.environ, **extra), text=True,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT)

    def test_quiet_failure_and_stale_object(self):
        self.assertEqual(self.invoke("check.sh").returncode, 17)
        self.program("lean", 'echo "not complete" >"$2"; exit 21')
        self.assertEqual(self.invoke("one.sh").returncode, 21)
        self.assertEqual(self.output.read_text(), "old")

    def test_no_output(self):
        self.program("lean", "exit 0")
        self.assertNotEqual(self.invoke("one.sh").returncode, 0)
        self.assertEqual(self.output.read_text(), "old")

    def test_bad_diagnostic(self):
        for text in ("PANIC", "declaration uses `sorry`", "uncaught exception"):
            self.program("lake", f"echo '{text}'")
            result = self.invoke("check.sh")
            self.assertNotEqual(result.returncode, 0)
            self.assertIn(text, result.stdout)

    def test_timeout(self):
        self.program("lean", 'exec sleep 5')
        self.assertEqual(self.invoke("one.sh", T="0.1").returncode, 124)
        self.assertEqual(self.output.read_text(), "old")

    def test_success(self):
        self.program("lean", 'echo fresh >"$2"')
        self.assertEqual(self.invoke("one.sh").returncode, 0)
        self.assertEqual(self.output.read_text(), "fresh\n")
        self.program("lake", "echo 'Build completed successfully'")
        self.assertEqual(self.invoke("check.sh").returncode, 0)


if __name__ == "__main__":
    unittest.main()
