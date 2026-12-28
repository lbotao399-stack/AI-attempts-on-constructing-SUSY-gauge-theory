"""Replay the nonlinear, multiplicity-preserving model in finite_source_bv.md."""
from pathlib import Path
from runpy import run_path
import unittest


alg = run_path(str(Path(__file__).with_name("source_jets.py")))
Chart, Poly = alg["Chart"], alg["Poly"]


def model(M, K):
    parity = {"x": 0, "y": 0, "tau": 1}
    parity.update({(name, m, k): int(name == "psi") for name in ("U", "psi", "V", "L")
                   for m in range(1, M+1) for k in range(K+1)})
    c = Chart(parity)
    x, y, tau = (c.b[key] for key in ("x", "y", "tau"))
    U, psi, V, L = (c.jet(name, M, K) for name in ("U", "psi", "V", "L"))
    A = V + U*L
    dU = psi.times(x, 1)+A.times(tau, 2)
    images = {"U": dU, "psi": A.times(y, 1), "V": -(dU*L)}
    differential = {"tau": -x*y}
    for name, jet in images.items():
        for (m, k), g in jet.data.items():
            differential[name, m, k] = g
    return c, differential, A, A*A


class TestSourceJets(unittest.TestCase):
    def test_master(self):
        for M, K in [(1, 0), (1, 1), (2, 2), (3, 3), (4, 4)]:
            c, d, A, square = model(M, K)
            for g in d.values():
                self.assertFalse(c.act(d, g))
            for f in [A, square]:
                for w in f.data.values():
                    self.assertFalse(c.act(d, w))
            W = sum((A+square).data.values(), Poly())
            S = c.action(d, W)
            self.assertFalse(c.half_square(S))
            self.assertFalse(c.laplacian(S))
            if M*K <= 4:
                # Compute the second-order product rule independently.
                self.assertFalse(c.laplacian(S*S))
            for key in c.index:
                self.assertFalse(c.deriv(d.get(key, Poly()), key))
            print(f"M={M} K={K}: {c.size} BV pairs, {len(S)} monomials")

    def test_readout(self):
        c, d, A, _ = model(3, 4)
        S = c.action(d, sum(A.data.values(), Poly()))
        u = ("U", 1, 0)
        l = ("L", 1, 0)
        mix = c.deriv(c.deriv(A[2, 0], u), l)
        self.assertEqual(mix, c.one)
        # d V = -x psi L - tau (V+U L) L with the step shifts.
        f = c.deriv(S, ("V", 3, 2), True)
        for key in ("tau", u, l, l):
            f = c.deriv(f, key)
        self.assertEqual(f, -2*c.one)
        # The psi antifield has the opposite cotangent sign.
        f = c.deriv(S, ("psi", 2, 1), True)
        self.assertEqual(c.deriv(c.deriv(f, u), l), -c.b["y"])
        self.assertEqual(c.deriv(S, "tau", True), c.b["x"]*c.b["y"])

    def test_cutoffs_and_errors(self):
        c, d, A, _ = model(3, 3)
        U = ("U", 1, 2)
        wrong = dict(d, tau=-d["tau"])
        expected = 2 * (c.b["x"]*c.b["y"]*c.b["V", 1, 0])
        self.assertEqual(c.act(wrong, wrong[U]), expected)
        S = c.action(wrong, A[1, 0])
        self.assertTrue(c.half_square(S))
        self.assertEqual(c.deriv(c.half_square(S), U, True), -expected)
        # Dropping only the cubic contact breaks the master equation.
        V = ("V", 3, 2)
        wrong = dict(d)
        bad = c.b["tau"]*c.b["U", 1, 0]*c.b["L", 1, 0]*c.b["L", 1, 0]
        wrong[V] = wrong[V] + bad
        self.assertTrue(c.act(wrong, wrong[V]))
        self.assertTrue(c.half_square(c.action(wrong, A[3, 2])))
        # A projection killing the intermediate spinor misses the bracket.
        projected = dict(d)
        del projected["psi", 1, 1]
        self.assertTrue(c.act(projected, projected[U]))

    def test_original_trace(self):
        c = Chart({"U": 0, "V": 0, "tau": 1})
        keys = ("U", "V")
        S = c.action({"U": c.b["tau"]*c.b["V"]}, Poly())
        # On original sources at m=1 the unary p is the off-diagonal
        # U <- V. Contract the two ordered derivatives with each projection.
        for pi, scale in [(((1, 0), (0, 0)), 0), (((0, 0), (0, 1)), 0),
                          (((1, 0), (1, 0)), 1), (((0, 0), (-3, 1)), -3)]:
            self.assertEqual(tuple(tuple(sum(pi[i][r]*pi[r][j] for r in range(2))
                                         for j in range(2)) for i in range(2)), pi)
            lap = sum((pi[i][j] * c.deriv(c.deriv(S, b, True), a)
                       for i, a in enumerate(keys) for j, b in enumerate(keys)), Poly())
            self.assertEqual(lap, scale*c.b["tau"])


if __name__ == "__main__":
    unittest.main()
