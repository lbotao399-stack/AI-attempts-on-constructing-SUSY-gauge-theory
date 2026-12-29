"""Offline checks of the audit reader, including deliberate bad inputs."""
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
import unittest


V = runpy.run_path(str(Path(__file__).with_name("verify_review.py")))


class Verification(unittest.TestCase):
    def test_reports(self):
        with tempfile.TemporaryDirectory() as stage:
            f = Path(stage) / "log"
            a = "'a' does not depend on any axioms"
            b = "'b' depends on axioms: [propext,\n  Classical.choice, Quot.sound]"
            good = a + "\n" + b + "\n"
            f.write_text(good)
            V["reports"](f, {"a", "b"})
            for bad in (good + a, b, a, good + "warning: untrusted",
                        good.replace("Quot.sound", "sorryAx"),
                        good.replace("propext", "newHypothesis"),
                        good.replace("'a'", "'c'")):
                with self.subTest(bad=bad), self.assertRaises(ValueError):
                    f.write_text(bad)
                    V["reports"](f, {"a", "b"})

    def test_edges(self):
        edges = {"a": {"b", "c"}, "b": {"a"}, "c": {"d"}, "d": set()}
        self.assertEqual(V["shortest"](edges, "a", "d"), ["a", "c", "d"])
        with self.assertRaises(ValueError):
            V["shortest"](edges, "d", "a")

    def test_pinned_driver(self):
        with tempfile.TemporaryDirectory() as tmp:
            src = Path(tmp) / "src"
            V["extract"](src)
            original = src / V["POINT"] / "verify.py"
            data = original.read_bytes()
            choose = V["choose_driver"]
            self.assertEqual(choose(src, 5400), original)
            with self.assertRaises(ValueError):
                choose(src, 0)
            driver = choose(src, 21600)
            self.assertNotEqual(driver, original)
            self.assertEqual(data, original.read_bytes())
            self.assertEqual(driver.read_bytes().replace(b"timeout=21600", b"timeout=5400"), data)
            def check_sources(path):
                return subprocess.run([sys.executable, "-I", "-B", "-W", "error",
                                       str(path), "--sources-only"], check=True,
                                      capture_output=True)
            self.assertEqual(check_sources(driver).stdout, check_sources(original).stdout)
            target = src / V["POINT"] / "PartnerGap.lean"
            target.write_bytes(target.read_bytes() + b"\n")
            with self.assertRaises(subprocess.CalledProcessError):
                check_sources(driver)


if __name__ == "__main__":
    unittest.main()
