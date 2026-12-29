"""Discrete and algebraic checks for compact_response.md."""
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path
import random
from runpy import run_path
from unittest import TestCase, main

import numpy as np
from scipy.linalg import block_diag

probe = run_path(str(Path(__file__).with_name("chiral_probe.py")))
plan = probe["plan"]
simple = probe["simple_product"]


def fingerprint(result):
    return (result["positive_bilinears"], result["negative_bilinears"],
            result["first_yukawa_degree"])


class Response(TestCase):
    def test_graph(self):
        rng = random.Random(612)
        for _ in range(700):
            n, m = rng.randrange(8), rng.randrange(9)
            A = [rng.randrange(9) for i in range(n)]
            L = [rng.randrange(9) for j in range(m)]
            adj = [[i for i in range(n) if rng.random() < .4] for j in range(m)]
            got = plan(A, list(zip(L, adj)))
            S = set(got["positive_factors"])
            N = set(got["neighbor_blocks"])
            T = set(got["negative_factors"])
            self.assertEqual(T, set(range(n))-S)
            self.assertEqual(N, {j for j, e in enumerate(adj) if S.intersection(e)})
            defect = lambda s: (sum(A[i] for i in s)
                                - sum(L[j] for j, e in enumerate(adj) if s.intersection(e)))
            want = max(defect(set(ids)) for k in range(n+1) for ids in combinations(range(n), k))
            self.assertEqual(defect(S), want)
            self.assertEqual(fingerprint(got), (want, want+sum(L)-sum(A), 2*sum(L)))
            F = got["paired_units_by_row"]
            self.assertEqual(sum(map(sum, F)), sum(A)-want)
            for i, a in enumerate(A):
                self.assertLessEqual(sum(F[i]), a)
                if i in T:
                    self.assertEqual(sum(F[i]), a)
                for j in range(m):
                    self.assertGreaterEqual(F[i][j], 0)
                    if i not in adj[j] or (i in T and j in N):
                        self.assertEqual(F[i][j], 0)
            for j, b in enumerate(L):
                col = sum(row[j] for row in F)
                self.assertLessEqual(col, b)
                if j in N:
                    self.assertEqual(col, b)

    def test_types(self):
        # name, labels, real vs paired, A_i, L_b for the basic class
        rows = [("A2", [1, 0], "paired", 3, 1), ("A2", [1, 1], "real", 3, 3),
                ("B2", [1, 0], "real", 3, 1), ("C3", [1, 0, 0], "paired", 4, 1),
                ("D4", [1, 0, 0, 0], "real", 6, 1),
                ("G2", [1, 0], "real", 4, 1), ("F4", [0, 0, 0, 1], "real", 9, 3),
                ("E6", [1, 0, 0, 0, 0, 0], "paired", 12, 6),
                ("E7", [0, 0, 0, 0, 0, 1, 0], "paired", 18, 12)]
        for name, labels, kind, a, b in rows:
            result = simple([[name, 1]], [[kind, 1, labels]])
            self.assertEqual(fingerprint(result), (a-b, 0, 2*b))
        # No matter in the adjoint-only E8 example.
        self.assertEqual(fingerprint(simple([["E8", 2]], [])), (60, 0, 0))
        self.assertEqual(fingerprint(simple([["A1", 3]], [["real", 3, [2]]])), (0, 12, 36))

    def test_products(self):
        G = [["A2", 1], ["A1", 1]]
        separate = simple(G, [["paired", 1, [1, 0], []], ["paired", 4, [], [1]]])
        linked = simple(G, [["paired", 1, [0, 1], [1]]])
        self.assertEqual(fingerprint(separate), (2, 2, 10))
        self.assertEqual(fingerprint(linked), (0, 0, 10))
        self.assertEqual(fingerprint(plan([], [[2, []]])), (0, 2, 4))
        # Two quaternionic factors admit a real unpaired tensor product.
        so4 = simple([["A1", 1], ["A1", 2]], [["real", 1, [1], [1]]])
        self.assertEqual(fingerprint(so4), (3, 0, 6))
        with self.assertRaises(ValueError):
            simple(G, [["real", 1, [], [1]]])
        with self.assertRaises(ValueError):
            simple(G, [["real", 1, [0, 1], [1]]])
        for bad in [(-2, []), (1, [3]), (True, [0]), (1.0, [])]:
            with self.assertRaises(ValueError):
                plan([2], [bad])

    def test_projection(self):
        for L, D in product(range(7), range(14)):
            for j in range(D+1):
                degree = 2*L+2*j
                q = Fraction(1)
                for ell in range(1, D+1):
                    q *= Fraction(2*L+2*ell-degree, 2*ell)
                self.assertEqual(q, int(j == 0))

    def test_cut_block_pfaffian(self):
        # The mixed case in section 3. Units here are quaternionic lines.
        q = run_path(str(Path(__file__).with_name("check_sqcd_excess.py")))
        quat, symp, mixed = q["quat"], q["symp"], q["mixed"]
        pf = q["bp"]["integrate"]
        # Two S positive lines, two T positive and one T negative.
        # One S matter line and two T matter lines. This small test uses
        # a pairing of one negative line with a regular positive line in T.
        Js = -symp(2)
        Jt = block_diag(-symp(2), symp(1))
        C = block_diag(Js, Jt)
        kinetic = np.zeros_like(C)
        kinetic[6:8, 8:10] = np.eye(2)
        kinetic[8:10, 6:8] = -np.eye(2)
        Xs, Xt, spill = quat(2, 1), quat(2, 2), quat(2, 1)
        X = block_diag(Xs, Xt, np.zeros((2, 0)))
        source = lambda s, t: block_diag(s*np.eye(4), np.zeros((4, 4)), t*np.eye(2))

        def value(alpha, beta):
            Y = X.copy()
            Y[4:8, :2] += alpha*spill
            Y[:4, 2:] += beta*quat(2, 2)
            W = 1j*C@Y
            def term(P):
                top = C@(kinetic+source(int(0 in P), int(1 in P)))
                # Four positive gluino lines and three positive matter lines
                # have C=-J. Normalize against the positive oriented mass.
                return (-1)**7 * pf(np.block([[top, W], [-W.T, np.zeros((6, 6))]]))
            return mixed(term, 2)

        ref = value(0., 0.)
        expected = np.sqrt(np.linalg.det(Xs.conj().T@Xs)*np.linalg.det(Xt.conj().T@Xt))
        self.assertGreater(ref.real, 1.e-8)
        np.testing.assert_allclose(ref, expected, rtol=1.e-10, atol=1.e-10)
        for a in [-15., 1., 4.5]:
            np.testing.assert_allclose(value(a, 0.), ref, rtol=1.e-10, atol=1.e-10)
        # A second cross in the forbidden direction spoils saturation.
        self.assertGreater(abs(value(1., 1.)-ref), 1.e-8)


if __name__ == "__main__":
    main()
