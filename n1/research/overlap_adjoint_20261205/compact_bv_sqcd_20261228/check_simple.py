"""Small algebra checks for the simple-group scale and Ward notes."""
from collections import Counter
from fractions import Fraction as F
import cmath
from itertools import combinations, product
from pathlib import Path
from runpy import run_path
import unittest

import numpy as np
import sympy as sp

api = run_path(str(Path(__file__).with_name("jets.py")))
Simple, Characters = api["Simple"], api["Characters"]
ov = run_path(str(Path(__file__).with_name("overlap.py")))


def trace_pairs():
    """For (u,v) in Spin(4), v normalizes Q8 and u v^-1 is in Q8."""
    axes = range(4)
    qs = [tuple(s*int(i == j) for i in axes) for j in axes for s in (1, -1)]
    octa = qs + [tuple(sp.Rational(x, 2) for x in t) for t in product((-1, 1), repeat=4)]
    for i, j in combinations(axes, 2):
        for p, q in product((-1, 1), repeat=2):
            octa.append(tuple((p*(k == i)+q*(k == j))*sp.sqrt(2)/2 for k in axes))
    assert len(set(octa)) == 48
    pairs = Counter()
    for v in octa:
        for r in qs:
            scalar = r[0]*v[0]-sum(r[i]*v[i] for i in (1, 2, 3))
            pairs[2*scalar, 2*v[0]] += 1
    return pairs


def spin_multiplicities():
    pairs = trace_pairs()
    assert sum(pairs.values()) == 384
    t = Counter()
    for (a, b), m in pairs.items():
        v = a*b
        curvature = a**2+b**2-2
        s = [1, a, a**2-1, a**3-2*a]
        r = [1, b, b**2-1, b**3-2*b]
        for charge, letter in ((1, a), (-1, b)):
            for key, rep in (("F", curvature), ("derivative", curvature*v),
                             ("Bianchi", (curvature-1)*v)):
                t[key, charge] += m*a*letter*rep
        for k in range(4):
            t["f", 2*k-3] += m*a*s[k]*r[3-k]
            t["d", 2*k-3] += m*a*[1, a, 1, 0][k]*[1, b, 1, 0][3-k]
    return {k: sp.expand(v)/384 for k, v in t.items()}


def delta(h, q, fields, out, profile=0):
    """Divergence degree allowed by charge and inversion, else None."""
    weight, charge = out
    d = F(9, 2)+sum(w-4 for w, _ in fields)-weight-profile
    T = F(q+sum(r for _, r in fields)-charge, 2*h)
    if T.denominator != 1 or d < 0 or (d-F(9+q, 2)+h*T) % 2:
        return None
    return d


class SimpleChecks(unittest.TestCase):
    def test_spin(self):
        t = spin_multiplicities()
        self.assertEqual({k: v for k, v in t.items() if v}, {
            ("F", 1): 1, ("derivative", -1): 2, ("Bianchi", -1): 1, ("d", -1): 1})
        # The proposed vector is independent of a scalar test derivative.
        c, gamma = ov["CM"], ov["GAMMA"]
        m = c @ gamma[0] @ gamma[1]
        self.assertTrue(np.array_equal(m, m.T))
        self.assertEqual(np.linalg.matrix_rank(m), 2)
        self.assertEqual(np.trace(m.T @ c), 0)

    def test_colors(self):
        table = {"A1": (1,), "E6": (6,), "E7": (1,), "E8": (7,), "F4": (1,), "G2": (2,)}
        for n in range(2, 9):
            table[f"A{n}"] = (1, n)
            table[f"B{n}"] = (2,)
            table[f"C{n}"] = (1,)
            if n >= 4:
                table[f"D{n}"] = (2,)
        for name, support in table.items():
            g = Simple(name)
            c = Characters(g)
            self.assertEqual(tuple(i+1 for i, x in enumerate(c.ad) if x), support)
            self.assertEqual(dict(c.multiply_adams(c.ad, c.ad, 1))[c.ad], len(support))
            # Symmetric and alternating multiplicities by permutation traces.
            self.assertEqual(dict(c.multiply_adams(c.zero, c.ad, 2)).get(c.ad, 0), len(support)-2)
            h = g.hdual
            m = 2*h
            for shift in range(-2*m, 2*m+1):
                phase = sum(cmath.exp(2j*cmath.pi*((j*shift) % m)/m) for j in range(m))
                self.assertLess(abs(phase-m*(shift % m == 0)), 1.e-12)
            self.assertEqual(((-3-1) % m == 0), h == 2)
            self.assertEqual(((-3-3) % m == 0), h == 3)
        self.assertEqual(6 % 4, 2)

    def test_su_normalizations(self):
        for n in (2, 3, 4, 5):
            a = ov["su_generators"](n)
            d = len(a)
            # The normalized trace metric is 1/(2n) on each physical generator.
            tr = -np.einsum("aij,bji->ab", a, a).real/n
            np.testing.assert_allclose(tr, np.eye(d)/(2*n), atol=1.e-14)
            cube = np.einsum("aij,bjk,cki->abc", a, a, a, optimize=True)
            bracket = -2*(cube-cube.swapaxes(0, 1)).real
            got = np.einsum("aij,bij->ab", bracket, bracket)
            np.testing.assert_allclose(got, 2*n*n*tr, atol=1.e-13)
            sym = (cube+cube.swapaxes(0, 1)).imag
            self.assertEqual(np.linalg.norm(sym) < 1.e-12, n == 2)
            self.assertTrue(np.allclose(sym, sym.swapaxes(0, 2)))
            che = -2*np.einsum("aij,bji->ab", a, a.conj()).real
            def apply(t):
                return np.einsum("ai,bj,ck,ijk->abc", che, che, che, t, optimize=True)
            np.testing.assert_allclose(apply(sym), -sym, atol=1.e-13)
            np.testing.assert_allclose(apply(bracket), bracket, atol=1.e-13)
            cg = 2*n*n
            b = F(11*cg, 24)-F(cg, 12)
            self.assertEqual(b/(2*n), F(3*n, 8))
            self.assertEqual(6*F(d, 3), 2*d)
            self.assertEqual(tuple(x*F(d, 3) for x in (-72, 144, 144, -72)),
                             (-24*d, 48*d, 48*d, -24*d))

    def test_charge_shift(self):
        out = (3, 2)
        for h in range(2, 16):
            fs = [(F(7, 2), -1)]+[(4, -2)]*(h-2)
            self.assertEqual(delta(h, -1, fs, out), 1 if h % 2 else None)
            self.assertEqual(delta(h, 2*h-1, fs, out), delta(h, -1, fs, out))
            candidate = [(3, q) for q in (-2, 0, 2)]+[(F(7, 2), q) for q in (-1, 1)]
            candidate += [(4, q) for q in (-2, 0, 2)]
            for u, v, k in product(candidate, candidate, range(2)):
                self.assertIn(delta(h, -1, [u], v, k), (None, 0))

    def test_coefficient_transport(self):
        # Noncommuting matrices. Check every level including s=N, where
        # subtraction of the transported forcing is still present.
        rng = np.random.default_rng(9912)
        ratios = [9, 9, 27, 81, 81, 243]
        n = len(ratios)
        matrices = [(np.eye(5)+rng.normal(size=(5, 5))/r)/np.sqrt(r) for r in ratios]
        def chain(i, j):
            result = np.eye(5)
            for m in matrices[i:j]:
                result = result @ m
            return result
        def backward(start):
            z = [rng.normal(size=5)*np.prod(np.array(ratios[i:], float)**(-1.5)) for i in range(n)]
            def tail(s):
                return sum((np.linalg.solve(chain(i, s), z[i]) for i in range(s)), np.zeros(5))
            w = start+tail(n)
            c = np.array(start, float)
            for s in reversed(range(n+1)):
                np.testing.assert_allclose(c, chain(s, n) @ w-tail(s), rtol=1.e-12, atol=1.e-14)
                if s:
                    c = matrices[s-1] @ c+z[s-1]
            return w
        w1 = backward([0, 0, 1, 0, 1])
        w2 = backward([0, 0, 0, 0, 1])
        q = w1[-1]/w2[-1]
        w = w1-q*w2
        self.assertLess(abs(w[-1]), 1.e-14)
        self.assertLess(abs(q-1)+np.linalg.norm(w[2:4]-w[:2]-[1, 0]), 0.05)


if __name__ == "__main__":
    unittest.main()
