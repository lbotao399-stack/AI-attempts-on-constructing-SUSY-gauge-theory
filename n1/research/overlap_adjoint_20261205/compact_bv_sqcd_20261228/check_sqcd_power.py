"""Exhaustive low-rank commuting and scalar score checks for sqcd_power.md."""
from pathlib import Path
from runpy import run_path
import unittest

mod = run_path(str(Path(__file__).resolve().with_name("sqcd_power.py")))
dim, ncol, power = (mod[name] for name in ("dim", "ncol", "power"))


class Powers(unittest.TestCase):
    def test_threshold(self):
        cases = charts = 0
        for kind in ("SU", "U", "O", "Sp"):
            for c in range(1, 11):
                d = dim(kind, c)
                if not d:
                    continue
                for f in range(1, 4*c+4):
                    a = 2*ncol(kind, c, f)-6*d
                    exceptional = d == f == 1
                    result = (max(0, a), int(a == 0 or exceptional))
                    self.assertEqual(power(kind, c, f), result, (kind, c, f))
                    cases += 1
                    for desc, score in mod["commuting"](kind, c, f, True):
                        charts += 1
                        self.assertTrue(score[0] < result[0] or
                                        (exceptional and score == (0, 0)),
                                        (kind, c, f, desc, score))
                    for r, score in mod["matter"](kind, c, f):
                        if a >= 0:
                            self.assertEqual(score, (a, 0), (kind, c, f, r))
                        else:
                            self.assertLess(score[0], 0, (kind, c, f, r))
        print(f"{cases} theories and {charts} commuting tuple bounds checked.")

    def test_small_isomorphisms(self):
        for f in range(20):
            self.assertEqual(power("Sp", 1, 2*f), power("SU", 2, f))
            self.assertEqual(power("O", 2, f), power("U", 1, f))
        self.assertEqual(power("O", 4, 0), (0, 2))
        self.assertEqual(power("U", 2, 0), (4, 1))
        self.assertEqual(power("SU", 3, 4), (0, 1))
        self.assertEqual(power("SU", 4, 6), (6, 0))
        self.assertEqual(power("O", 3, 3), (0, 1))
        self.assertEqual(power("Sp", 2, 8), (4, 0))

    def test_partitions(self):
        parts = mod["partitions"]
        self.assertEqual([len(parts(i)) for i in range(11)],
                         [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42])
        for i in range(11):
            self.assertEqual(len(parts(i)), len(set(parts(i))))
            for part in parts(i):
                self.assertEqual(sum(part), i)
                self.assertEqual(part, tuple(sorted(part, reverse=True)))


if __name__ == "__main__":
    unittest.main()
