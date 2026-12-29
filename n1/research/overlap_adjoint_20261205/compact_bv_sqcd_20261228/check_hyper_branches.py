"""Orbit, moment and spin ranks on mixed branches of N=2 SQCD."""
from pathlib import Path
from runpy import run_path
from unittest import TestCase, main

import numpy as np

m = run_path(str(Path(__file__).with_name("hyper_model.py")))
branches, flat_pair = m["branches"], m["flat_pair"]


def values(A):
    s = np.linalg.svd(A, compute_uv=False)
    return s[s > 1.e-9]


class VacuumBranches(TestCase):
    def test_maximum(self):
        for u in (False, True):
            for n in range(2-int(u), 27):
                for f in range(4*n+1):
                    table = branches(n, f, u)
                    p = (min(n, f//2) if u else (f//2 if f < 2*n-2 else n))
                    self.assertGreaterEqual(table[p], 2*(n-int(not u)))
                    self.assertTrue(all(value < table[p] for k, value in table.items()
                                        if k != p))
        self.assertEqual([max(branches(3, f).values()) for f in range(7)],
                         [4, 4, 6, 10, 16, 28, 40])

    def test_ranks_and_exact_cancellation(self):
        for u in (False, True):
            for n in range(2-int(u), 5):
                for f in sorted({1, n, 2*n-2, 2*n} - {0}):
                    for p, dim in branches(n, f, u).items():
                        h, phi = flat_pair(n, f, p, u)
                        self.assertLess(np.linalg.norm(h.constraints(phi)), 1.e-10)
                        L = h.orbit(phi)
                        D = h.jacobian(phi)
                        np.testing.assert_allclose(D@L, 0., atol=2.e-10)
                        a, b = values(L), values(D)
                        self.assertEqual(len(a), h.d-max(0, n-p-int(not u)))
                        self.assertEqual(2*h.n-len(a)-len(b), dim)
                        masses = values(h.vertex(phi))
                        self.assertEqual(2*len(masses), 3*len(a)+len(b))
                        self.assertAlmostEqual(2*np.log(2*masses).sum(),
                                               3*np.log(a).sum()+np.log(b).sum(),
                                               places=7)

    def test_singular_intersection(self):
        h, phi = flat_pair(3, 3, 1)
        zero = np.zeros_like(phi)
        # The origin has a much larger linearized quotient tangent than any branch.
        self.assertEqual(len(values(h.jacobian(zero)))+len(values(h.orbit(zero))), 0)
        self.assertGreater(2*h.n, max(branches(3, 3).values()))
        # A norm-small perturbation of the hyper frame splits one gauge direction.
        rng = np.random.default_rng(767)
        z = rng.normal(size=h.n)+1j*rng.normal(size=h.n)
        pert = phi+1.e-4*z
        self.assertEqual(len(values(h.orbit(pert))), h.d)
        self.assertLess(values(h.orbit(pert))[-1], 1.e-3)
        self.assertGreater(np.linalg.norm(h.constraints(pert)), 1.e-5)


if __name__ == "__main__":
    main()
