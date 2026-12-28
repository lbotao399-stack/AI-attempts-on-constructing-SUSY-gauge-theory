"""Exercise the frozen field graph at its live source boundary."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
DRIVER = "replay_field_snapshot.py"


class Replay(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.parent = Path(folder.name)
        self.root = self.parent / HERE.relative_to(REPO)
        self.env = dict(os.environ, GIT_DIR=subprocess.check_output(
            ["git", "rev-parse", "--absolute-git-dir"], cwd=HERE, text=True).strip())
        for name in (DRIVER, "evidence.json", "lean-toolchain", "lake-manifest.json",
                     "XuGap", "PhysicalFields", "LocalBounds"):
            src, dest = HERE / name, self.root / name
            dest.parent.mkdir(parents=True, exist_ok=True)
            if src.is_dir():
                shutil.copytree(src, dest)
            else:
                shutil.copyfile(src, dest)
        for name in ("ChiralRootDescent.lean", "MassGapBootstrap.lean", "verify_lean_suite.py"):
            dest = self.parent / "lean" / name
            dest.parent.mkdir(exist_ok=True)
            shutil.copyfile(REPO / "lean" / name, dest)

    def replay(self, expected="", *, full=False):
        cmd = [sys.executable, "-I", "-B", "-W", "error", str(self.root / DRIVER),
               str(self.parent / "out")]
        if not full:
            cmd.append("--sources-only")
        r = subprocess.run(cmd, text=True, capture_output=True, cwd=HERE, env=self.env)
        if expected:
            self.assertNotEqual(r.returncode, 0, r.stdout)
            self.assertIn(expected, r.stderr)
        else:
            self.assertEqual(r.returncode, 0, r.stderr)
            self.assertIn("modules=690 theorems=4107 inputs="
                          "bc596a8b2ac56e80474012ba7913e028eb5f489dcfeab2d268bd57f9e098fc99", r.stdout)

    def test_changed_score_and_wider_prelude(self):
        f = self.root / "evidence.json"
        data = json.loads(f.read_bytes())
        data["version"] = "changed"
        data["modules"]["XuGap.Unrelated"] = "0" * 40
        f.write_text(json.dumps(data))
        (self.root / "XuGap.lean").write_text("import XuGap.Unrelated\n")
        (self.root / "verify.py").write_text("raise RuntimeError('live accounting executed')\n")
        self.replay()

    def test_stale_live_pin(self):
        f = self.root / "evidence.json"
        data = json.loads(f.read_bytes())
        data["modules"]["MassGapBootstrap"] = "0" * 40
        f.write_text(json.dumps(data))
        self.replay("live module pin mismatch: MassGapBootstrap")

    def test_stale_lean(self):
        (self.root / "XuGap/HookWord.lean").write_text("-- changed\n")
        self.replay("ValueError: XuGap.HookWord")

    def test_extra_source(self):
        (self.root / "PhysicalFields/LocalBounds/Spurious.lean").touch()
        self.replay("ValueError: module set")

    def test_changed_checker(self):
        (self.root / "PhysicalFields/verify_fields.py").write_text("pass\n")
        self.replay("field checker changed")

    def test_link(self):
        f = self.root / "LocalBounds/Small.lean"
        f.unlink()
        f.symlink_to(HERE / "LocalBounds/Small.lean")
        self.replay("expected regular source without links")

    @unittest.skipUnless(shutil.which("lean"), "needs the pinned Lean compiler")
    def test_object_pollution(self):
        (self.parent / "XuGap.olean").touch()
        self.env["LEAN_PATH"] = str(self.parent)
        self.replay("project objects in", full=True)


if __name__ == "__main__":
    unittest.main()
