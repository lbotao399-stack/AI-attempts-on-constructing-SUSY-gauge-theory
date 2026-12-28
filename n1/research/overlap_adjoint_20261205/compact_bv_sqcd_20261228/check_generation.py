"""Generator thresholds, color polarization and one-line coefficients."""
from collections import defaultdict
from itertools import permutations, product
from math import isqrt
from pathlib import Path
from runpy import run_path
import unittest
import numpy as np
import sympy as sp

ROOT = Path(__file__).resolve().parent
ov = run_path(str(ROOT/"overlap.py"))
Simple = run_path(str(ROOT/"lie_data.py"))["Simple"]


def weight_bound(k):
    k = max(k, 4)
    return k*(2+isqrt(k//2))


def inversion(x):
    return (-1)**sum(a > b for i, a in enumerate(x) for b in x[i+1:])


def ordered_product(factors):
    """Exterior expansion, cancelling all repetitions before sorting."""
    out = {(): 1}
    for factor in factors:
        nxt = defaultdict(int)
        for x, y in product(out, factor):
            if len(set(x+y)) < len(x+y):
                continue
            nxt[tuple(sorted(x+y))] += inversion(x+y)*out[x]*factor[y]
        out = {t: v for t, v in nxt.items() if v}
    return out


class Generators(unittest.TestCase):
    def test_cutoffs(self):
        self.assertEqual(weight_bound(9), 36)
        for k in range(4, 1001):
            w = weight_bound(k)
            self.assertGreaterEqual(w, k*(2+int((k/2)**0.5)))
            for base, m0 in ((3, 11), (4, 13)):
                self.assertGreaterEqual(w, 2*k)
                for g in range(1, 1+isqrt(k)):
                    m = 1+(2*g*(2*g+3) if base == 3 else 2*(g+1)*(g+2))
                    self.assertGreaterEqual(m, m0)
                    if k >= m:
                        self.assertGreaterEqual(2*w, k*(base+2*g))
                    # Twice the weight after removing one designated slot.
                    self.assertGreater(3*((m+1)//2-1), base+2*g+1)
        for key, deg in (("A2", 3), ("G2", 7), ("E6", 27), ("E8", 248)):
            g = Simple(key)
            print(key, "general upper cutoff", weight_bound(g.dim**2*deg**4))

    def test_polarize_alternating(self):
        # SO(3) on three copies. Extract the 5-linear part of
        # (w_1.w_2) det(w_1,w_2,w_3) on five combinations, then alternate
        # the two pairs of slots that have the same odd jet.
        coeff = sp.Matrix([[1, 2, 0, 4, 3], [0, -1, 2, 3, 1],
                           [2, 0, 1, 1, -2]])
        z = sp.symbols("z:5")
        v = sp.Matrix([[1, -1, 3, 5, 7], [0, 1, -1, 4, 2], [1, 1, -1, 0, 3]])
        a = v*sp.diag(*z)*coeff.T
        direct = sp.expand(a[:, 0].dot(a[:, 1])*a.det()).coeff(sp.prod(z))
        total = 0
        tensor = defaultdict(int)
        slots = (0, 0, 1, 1, 2)
        for i, j, k, h, m in permutations(range(5)):
            t = coeff[0, i]*coeff[1, j]*coeff[0, k]*coeff[1, h]*coeff[2, m]
            total += t*v[:, i].dot(v[:, j])*v[:, [k, h, m]].det()
            for col in range(3):
                for b in permutations(range(3)):
                    colors = dict(zip((i, j, k, h, m), (col, col, *b)))
                    f = [{(3*slots[o]+colors[o],): 1} for o in range(5)]
                    for key, val in ordered_product(f).items():
                        tensor[key] += val*inversion(b)*t
        self.assertEqual(direct, total)
        self.assertNotEqual(total, 0)
        self.assertEqual(total, -37922)
        self.assertEqual({k: v for k, v in tensor.items() if v}, {
            (0, 1, 3, 5, 6): 115, (0, 2, 3, 4, 6): -115,
            (0, 1, 4, 5, 7): 115, (1, 2, 3, 4, 7): -115,
            (0, 2, 4, 5, 8): 115, (1, 2, 3, 5, 8): -115,
        })
        self.assertFalse(ordered_product([{(1,): 1}, {(1,): 1}]))
        self.assertEqual(ordered_product([{(5,): 1}, {(1,): 2}]), {(1, 5): -2})

    def test_symmetric_cubic(self):
        # The expression in (9) with 5 spinors, A a pair, B a cubic.
        # z,z' are two dual curvatures, so their contraction is a delta.
        t = 1j*ov["su_generators"](3)
        trace = np.einsum("aij,bjk,cki->abc", t, t, t)
        d = 2*(trace+trace.swapaxes(0, 1))
        np.testing.assert_allclose(d.imag, 0, atol=1.e-14)
        np.testing.assert_allclose(d, d.transpose(2, 1, 0), atol=1.e-14)
        self.assertAlmostEqual(np.vdot(d, d).real, 40./3)
        g = np.eye(8)
        c1 = np.einsum("ab,cu->abcu", g, g)
        c2 = d
        one_line = np.einsum("abcu,uv,vde->abcde", c1, g, c2)
        target = np.einsum("ab,cde->abcde", g, d)
        np.testing.assert_allclose(one_line, target, atol=1.e-14)
        # Project the two repeated jet classes on opposite sides of the
        # split and check a nonzero component after exterior reduction.
        wedge = target-target.swapaxes(0, 2)
        wedge -= wedge.swapaxes(1, 3)
        self.assertGreater(np.linalg.norm(wedge), 1.)
        # Chevalley acts by -transpose on a defining complex basis.
        r = -t.swapaxes(1, 2)
        turned = np.einsum("aij,bjk,cki->abc", r, r, r)
        np.testing.assert_allclose(2*(turned+turned.swapaxes(0, 1)), -d, atol=1.e-14)


if __name__ == "__main__":
    unittest.main()
