"""Run with python3 -I -B checker/test_replay.py. Uses no compiled objects."""
from pathlib import Path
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


if __name__ == "__main__":
    unittest.main()
