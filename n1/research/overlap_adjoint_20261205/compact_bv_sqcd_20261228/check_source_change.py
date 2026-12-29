"""Finite source action with two chiralities and iterated contact changes."""
from itertools import product
from pathlib import Path
from runpy import run_path
from unittest import TestCase, main

s = run_path(str(Path(__file__).with_name("source_change.py")))
Chart, CotangentMap, bracket = s["Chart"], s["CotangentMap"], s["bracket"]


def example():
    # Two momentum-carrying multiplets at multiplicity 1, a zero-momentum
    # pair at 2 and a zero-momentum pair at 4.
    c = Chart({"x": 0, "y": 0, "t": 1,
               "a": 0, "A": 1, "b": 0, "B": 1, "c": 0, "C": 1, "d": 0, "D": 1})
    x, y, t, a, A, b, B, u, U, v, V = c.b.values()
    d = {"t": -x*y, "a": x*A+t*a, "A": y*a+t*A,
         "b": x*B-t*b, "B": -y*b-t*B, "c": x*U, "d": x*V}
    W = (a*B+A*b)*(u*V+U*v)
    g = {"c": a*b+A*B, "C": a*B-2*(A*b), "d": u*u+U*A*b,
         "D": u*U+2*a*b*a*B}
    return c, d, W, g


class TestChange(TestCase):
    def test_canonical_pairs(self):
        c, _, _, g = example()
        op = CotangentMap(c, g)
        new = {k: op.pull(f) for k, f in c.b.items()}
        self.assertEqual(new, {k: f+g.get(k, s["Poly"]()) for k, f in c.b.items()})
        star = {k: op.pull(f) for k, f in c.star.items()}
        for i, j in product(c.parity, repeat=2):
            self.assertFalse(bracket(c, star[i], star[j]))
            self.assertEqual(bracket(c, star[i], new[j]), -int(i == j)*c.one)
        for f in list(c.b.values())+list(c.star.values()):
            self.assertEqual(f, op.pull(op.pull(f), inverse=True))
            self.assertEqual(f, op.pull(op.pull(f, inverse=True)))
        # A genuine odd derivative sits to the left of the odd cotangent.
        self.assertEqual(star["C"], c.star["C"]-c.b["A"]*c.b["b"]*c.star["d"]
                         -c.b["c"]*c.star["D"])

    def test_qme(self):
        c, d, W, g = example()
        op = CotangentMap(c, g)
        self.assertTrue(W)
        action = c.action(d, W)
        new = op.differential(d)
        self.assertNotEqual(d, new)
        for law, connected in ((d, W), (new, op.pull(W))):
            for key, val in law.items():
                self.assertFalse(c.act(law, val), key)
            self.assertFalse(c.act(law, connected))
            S = c.action(law, connected)
            self.assertFalse(c.half_square(S))
            self.assertFalse(c.laplacian(S))
        self.assertEqual(op.pull(action), c.action(new, op.pull(W)))
        print("Action terms before/after the cotangent lift:", len(action), len(op.pull(action)))
        for k in ("x", "y", "t"):
            self.assertEqual(op.pull(c.star[k]), c.star[k])
        # Check Delta on mixed functions beyond the linear BV action.
        a, A = c.b["a"], c.b["A"]
        v, U = c.b["d"], c.b["C"]
        f = (c.star["d"]*v+c.star["D"]*a*A)*(c.star["C"]*U+c.star["a"]*a)
        self.assertTrue(c.laplacian(f))
        self.assertEqual(c.laplacian(op.pull(f)), op.pull(c.laplacian(f)))

    def test_reject(self):
        c, _, _, _ = example()
        for key, value in [("a", c.b["d"]), ("a", c.b["a"]),
                           ("c", c.b["B"]), ("c", c.star["A"])]:
            with self.assertRaises(ValueError):
                CotangentMap(c, {key: value})


if __name__ == "__main__":
    main()
