"""Run with python3 -I -B checker/test_replay.py. Uses no compiled objects."""
import contextlib
import io
from pathlib import Path
import sys
import runpy
import unittest

verify = runpy.run_path(str(Path(__file__).resolve().parents[1] / "verify.py"))
check = verify["check_replay"]
bundle = verify["bundle"]

COUNTS = {"M": 3, "N": 2}
AUDIT = """BUNDLE item M block
BUNDLE skipped M block._unsafe_rec
BUNDLE theorem M lemma
BUNDLE theorem N lemma
BUNDLE theorem N other
AUDIT 2 modules 5 declarations 3 theorem declarations
"""
TEXT = """skipped M block._unsafe_rec
ChargeReplay:thmDecl lemma: lean4lean took 1050
item M block
theorem M lemma
verified M 2 2 3
copy N lemma ChargeReplay.N.lemma true false
copy N other ChargeReplay.N.other false true
theorem N ChargeReplay.N.lemma
theorem N ChargeReplay.N.other
verified N 2 2 2
closed 2 modules 4 declarations
"""


class ReplayTest(unittest.TestCase):
    def test_success(self):
        inv = bundle(AUDIT, COUNTS)
        out = check(TEXT, inv, COUNTS)
        self.assertEqual((out["theorems"], out["items"], out["additions"]), (3, 4, 4))
        self.assertEqual(out["helpers"], [["M", "block._unsafe_rec"]])
        self.assertEqual(len(out["copies"]), 2)
        self.assertEqual(out["inventory_sha256"], verify["digest"](inv))

    def test_reject_bad_audits(self):
        for bad in (AUDIT.replace("lemma", "other"), AUDIT.replace("3 theorem", "2 theorem"),
                    AUDIT.replace("M block", "N block"), AUDIT.replace("._unsafe_rec", ""),
                    AUDIT.replace("BUNDLE theorem M lemma\n", "")):
            with self.subTest(bad=bad), self.assertRaises(SystemExit):
                bundle(bad, COUNTS)

    def test_reject_bad_replays(self):
        inv = bundle(AUDIT, COUNTS)
        changes = [("theorem M lemma", "item M lemma"), ("item M block", "item M other"),
                   ("verified M 2 2 3", "verified M 2 3 3"), ("verified M 2 2 3\n", ""),
                   ("theorem N ChargeReplay.N.lemma", "theorem N lemma"),
                   ("theorem N ChargeReplay.N.lemma\n", ""),
                   ("theorem N ChargeReplay.N.other", "theorem N ChargeReplay.N.lemma"),
                   ("ChargeReplay.N.lemma", "ChargeReplay.M.lemma"),
                   ("copy N lemma ChargeReplay.N.lemma true false\n", ""),
                   ("skipped M block._unsafe_rec", "skipped M lemma"),
                   ("true false", "false false"), ("false true", "true true"),
                   ("closed 2 modules", "closed 3 modules"), ("4 declarations", "5 declarations"),
                   ("theorem M lemma", "theorem M lemma\ntheorem M lemma"),
                   ("item M block", "PANIC\nitem M block")]
        for old, new in changes:
            with self.subTest(old=old, new=new), self.assertRaises(SystemExit):
                check(TEXT.replace(old, new), inv, COUNTS)


class KernelReplayTest(unittest.TestCase):
    def test_partitions(self):
        order = ["ChargeLimit.Foo", "ChargeLimit.Foo.Bar", "ChargeLimit.Food",
                 "ChargeLimit.G", "YM.Example", "Paper.Example"]
        for workers in (1, 2, 3, 5):
            groups = verify["replay_groups"](order, workers)
            self.assertEqual(len(groups), workers)
            for targets, names in groups:
                found = [m for m in order if any(m == t or m.startswith(t + ".") for t in targets)]
                self.assertCountEqual(found, names)
            self.assertCountEqual([m for _, names in groups for m in names], order)
        for modules, workers in [(order, 0), (order, 6), (order + order, 2),
                                 (["Unknown.Example"], 1), (["ChargeLimit"], 1)]:
            with self.subTest(modules=modules, workers=workers), self.assertRaises(SystemExit):
                verify["replay_groups"](modules, workers)

    def test_coverage(self):
        check_names = verify["replay_names"]
        msg = "replaying A\nreplaying B\n"
        self.assertEqual(check_names(msg, ["B", "A"]), ["A", "B"])
        for bad in ("", "replaying A\n", msg + msg, msg + "replaying C\n", msg.replace("B", "A")):
            with self.subTest(bad=bad), self.assertRaises(SystemExit):
                check_names(bad, ["A", "B"])

    def test_stream(self):
        def run(code):
            with contextlib.redirect_stdout(io.StringIO()) as log:
                text = verify["run_replay"]([sys.executable, "-I", "-c", code], Path.cwd(), None)
                self.assertEqual(log.getvalue(), text)
                return text

        self.assertEqual(run("print('replaying A')"), "replaying A\n")
        for bad in ("raise SystemExit(1)", "print('PANIC')",
                    "import sys; print('PANIC', file=sys.stderr)"):
            with self.subTest(bad=bad), self.assertRaises(SystemExit):
                run(bad)


if __name__ == "__main__":
    unittest.main()
