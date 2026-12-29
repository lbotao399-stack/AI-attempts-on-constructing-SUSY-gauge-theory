"""Exact torus cochains, half-slab phases, and the Cartan logarithm."""
from itertools import combinations
from unittest import TestCase, main

import numpy as np
import sympy as sp

planes = list(combinations(range(4), 2))
rng = np.random.default_rng(82418)


def pf(n):
    return n[0]*n[5]-n[1]*n[4]+n[2]*n[3]


def exact(links):
    return np.array([np.roll(links[j], -1, axis=i)-links[j]
                     -np.roll(links[i], -1, axis=j)+links[i]
                     for i, j in planes])


def reflect(c):
    out = []
    for a, (i, j) in zip(c, planes, strict=True):
        t = np.arange(a.shape[3])
        out.append(-a[..., (-t-1) % len(t)] if j == 3 else a[..., (-t) % len(t)])
    return np.array(out)


def cells16(c):
    rows = []
    for a, p in zip(c, planes, strict=True):
        i, j = sorted(set(range(4))-set(p))
        b = a+np.roll(a, -1, axis=i)
        rows.append(b+np.roll(b, -1, axis=j))
    return pf(rows)


class Phase(TestCase):
    def test_cell_formula(self):
        for shape in [(2,)*4, (4, 6, 4, 8), (5, 3, 6, 10)]:
            vol = np.prod(shape)
            for _ in range(15):
                h = rng.integers(-3, 4, size=6)
                n = np.array([x*shape[i]*shape[j] for x, (i, j) in zip(h, planes)])
                q = exact(rng.integers(-10, 11, size=(4,)+shape))+h[:, None, None, None, None]
                cell = cells16(q)
                self.assertEqual(cell.sum(), 16*pf(n))
                self.assertEqual(pf(n), vol*pf(h))
                np.testing.assert_array_equal(cells16(reflect(q)), -cell[..., ::-1])
                self.assertEqual(cells16(reflect(q)).sum(), -16*pf(n))
                # A nonzero-mode defect from a same-site product is visible.
                if shape == (4, 6, 4, 8):
                    self.assertNotEqual(pf(q).sum(), pf(n))

    def test_gluing(self):
        for n in [2, 4, 8]:
            shape = (4, 4, 6, 2*n)
            a = rng.integers(-2, 3, size=(4,)+shape)
            a[:3, ..., 0] = 0
            a[..., n:] = 0
            S = cells16(exact(a))
            self.assertEqual(S[..., :n].sum(), 0)
            self.assertEqual(S[..., n:].sum(), 0)
            # Two unrelated slabs with the same boundary links.
            x = rng.integers(-2, 3, size=(4,)+shape)
            y = x.copy()
            y[..., 1:n] += a[..., 1:n]
            q = exact(x)
            r = exact(y)
            self.assertEqual(cells16(q)[..., :n].sum(), cells16(r)[..., :n].sum())
            Q = cells16(reflect(r))
            self.assertEqual(cells16(q)[..., :n].sum(), -Q[..., n:].sum())

    def test_root_indices(self):
        for _ in range(120):
            n = rng.integers(-4, 5, size=6)
            self.assertEqual(pf(2*n), 4*pf(n))
            angle = .483
            x = np.exp(1j*angle)
            nu = -2*pf(n)
            self.assertAlmostEqual(abs((x/x.conjugate())**int(pf(n))
                                       -np.exp(-1j*angle*nu)), 0., places=12)
            u, v = rng.integers(-2, 3, size=(2, 6))
            for alpha in [u, v, u+v]:
                self.assertEqual(pf(alpha), pf(-alpha))
            # Exact discrete angular projection, more grid points than charge.
            nodes = np.arange(257)*2*np.pi/257
            ans = np.exp(2j*pf(n)*nodes).mean()
            self.assertLess(abs(ans-float(pf(n) == 0)), 3.e-14)

    def test_hessian(self):
        x, y = sp.symbols("x y", positive=True)
        roots = [x, y, x+y]
        F = sum(a**2*(sp.log(a)-sp.Rational(3, 2))/2 for a in roots)
        for u in (x, y):
            for v in (x, y):
                target = sum(sp.diff(a, u)*sp.diff(a, v)*sp.log(a) for a in roots)
                self.assertEqual(sp.simplify(sp.diff(F, u, v)-target), 0)
                for w in (x, y):
                    val = sum(sp.diff(a, u)*sp.diff(a, v)*sp.diff(a, w)/a for a in roots)
                    self.assertEqual(sp.simplify(sp.diff(F, u, v, w)-val), 0)


if __name__ == "__main__":
    main()
