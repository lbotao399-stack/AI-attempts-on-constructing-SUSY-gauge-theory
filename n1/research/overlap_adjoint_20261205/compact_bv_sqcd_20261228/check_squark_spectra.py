"""Independent group and frame checks of sqcd_spectra.md."""
from fractions import Fraction as F
from itertools import combinations
from math import comb, exp, log
from pathlib import Path
from runpy import run_path
from unittest import TestCase, main

import numpy as np

spectrum = run_path(str(Path(__file__).with_name("squark_spectra.py")))
Model, frames = spectrum["Model"], spectrum["frames"]
J = spectrum["symplectic_form"]


def algebra(m):
    """Hermitian trace-orthonormal directions by real projection."""
    cols = []
    n = m.m

    def add(h):
        if m.special:
            h = h-np.trace(h)*np.eye(n)/n
        if m.beta == 1:
            h = (h-h.conj())/2
        if m.beta == 4:
            j = J(m.c)
            h = (h-j@h.conj()@j.conj().T)/2
        for a in cols:
            h = h-2*np.vdot(a, h).real*a
        norm = np.linalg.norm(h)
        if norm > 1e-10:
            cols.append(h/(np.sqrt(2)*norm))

    for i in range(n):
        add(np.diag(np.eye(n)[i]))
    for i, j in combinations(range(n), 2):
        e = np.zeros((n, n))
        e[i, j] = 1
        add(e+e.T)
        add(1j*(e-e.T))
    return np.array(cols)


def mass_and_moment(m, matrices):
    H = algebra(m)
    if m.paired:
        Q, t = matrices
        cols = np.concatenate((H@Q, -H.conj()@t.T), axis=2)
        vectors = np.concatenate((Q, t.T), axis=1)
    else:
        cols = H@matrices
        vectors = matrices
    cols = cols.reshape(m.d, -1)
    return 2*(cols@cols.conj().T).real, cols@vectors.conj().ravel()


def models():
    for c in range(1, 8):
        yield Model("U", c, (3*c+1)//2)
        yield Model("USp", c, 2*((3*c+3)//2))
        if c >= 2:
            yield Model("SU", c, (3*c+1)//2)
            yield Model("SO", c, (3*c-2)//2)
    yield Model("SU", 3, 4)
    yield Model("O", 4, 5)


class TestCone(TestCase):
    def test_matrices(self):
        rng = np.random.default_rng(20261228)
        count = 0
        for m in models():
            s = np.sort(rng.uniform(.1, 2, size=m.c))
            b = .5*s[0]*m.special
            W = frames(m, s, b, rng)
            M, mu = mass_and_moment(m, W)
            self.assertEqual(M.shape, (m.d, m.d))
            np.testing.assert_allclose(mu, 0, atol=1e-13)
            np.testing.assert_allclose(np.linalg.eigvalsh(M), m.masses(s), atol=5e-13)
            if m.paired:
                Q, t = W
                meson = t@Q
                expect = np.sqrt(s**2-b*b)
                for a, shift in ((Q, b), (t.T, -b)):
                    self.assertAlmostEqual(np.linalg.det(a@a.conj().T).real, np.prod(s+shift))
            else:
                meson = W.T@W if m.beta == 1 else W.T@J(m.c)@W
                expect = np.repeat(s, m.m//m.c)
                np.testing.assert_allclose(meson.T, (-1 if m.beta == 4 else 1)*meson,
                                           atol=1e-13)
            sv = np.linalg.svd(meson, compute_uv=False)
            np.testing.assert_allclose(sv[:m.m], expect[::-1], atol=1e-13)
            np.testing.assert_allclose(sv[m.m:], 0, atol=1e-13)
            count += 1
        print(count, "classical groups with direct real moment and mass forms")

    def test_spectra(self):
        rng = np.random.default_rng(400)
        for m in models():
            s = np.sort(rng.uniform(.01, 3., size=(16, m.c)), axis=1)
            vals = m.masses(s)
            np.testing.assert_allclose(m.T(s)*16*np.pi**2, (vals**3).sum(axis=1), rtol=1e-13)
            v = m.T(s, gradient=True)[1]
            np.testing.assert_allclose((v*s).sum(axis=1), 3*m.T(s), rtol=1e-13)
            i, j = np.triu_indices(m.c, k=1)
            ratios = s[:, i]/s[:, j]
            ld = m.beta*np.log1p(ratios).sum(axis=1)
            if m.special:
                ld += np.log((s[:, :1]/s).sum(axis=1))
            x = s[:, :-1]/s[:, 1:]
            direct = m.log_cm+m.d*np.log(s[:, -1])+ld
            for h in range(1, m.c):
                direct += m.lie_dim(h)*np.log(x[:, h-1])
            np.testing.assert_allclose(np.log(vals).sum(axis=1), direct, atol=1e-12)

    def test_powers(self):
        count = 0
        for c in range(1, 25):
            for k in ("U", "SU", "SO", "USp"):
                for f in range(1, 128):
                    try:
                        m = Model(k, c, f)
                    except ValueError:
                        continue
                    self.assertGreaterEqual(m.f, m.m)
                    self.assertEqual(m.power(c), m.n-m.d)
                    self.assertGreaterEqual(m.power(c)-2*m.d, 0)
                    self.assertTrue(all(m.power(i) > 2*m.lie_dim(i) for i in range(1, c)))
                    count += 1
        print(count, "allowed group/flavor cases checked")
        for row in (("SO", 1, 8), ("SU", 2, 2), ("USp", 2, 9), ("U", 2, 1)):
            with self.assertRaises(ValueError):
                Model(*row)

    def test_duplicated_representations(self):
        # SU(2) and USp(2) at common f count 2f spin doublets. At fixed
        # trace R integrate x=s1/R and b/R in the SU formula exactly.
        for f in range(3, 10):
            a = f-2
            integral = F(0)
            for i in range(a+1):
                for j in range(a+1):
                    coeff = F(2*(-1)**(i+j)*comb(a, i)*comb(a, j), 2*(i+j)+1)
                    for k in range(2*(a-j)+1):
                        z = coeff*(-1)**k*comb(2*(a-j), k)
                        for l, scale in enumerate((1, -4, 4)):
                            power = 2*(a+j)+2+k+l
                            integral += z*scale*F(1, 2**power*power)
            su = Model("SU", 2, f)
            sp = Model("USp", 1, 2*f)
            self.assertAlmostEqual(su.log_volume+log(integral), sp.log_volume, places=10)
            np.testing.assert_allclose(su.masses([.3, .7]), sp.masses([1.]))
        # SO(2): holomorphic linear combinations give charge +/-1/2.
        # At equal norm the mass square is half the U(1) answer.
        for f in range(2, 13):
            so = Model("SO", 2, f)
            u = Model("U", 1, f)
            lhs = so.log_volume-(f-1)*log(4)-log(f-1)
            rhs = u.log_volume+log(2)/2-(2*f-1)*log(2)
            self.assertAlmostEqual(lhs, rhs, places=10)
            np.testing.assert_allclose(so.masses([.1, .9]), u.masses([.5])/2)

    def test_finite(self):
        m = Model("U", 1, 3)
        box = run_path(str(Path(__file__).with_name("sqcd_limits.py")))
        for filtered in (False, True):
            expected = box["Product"](4, filtered).log(1.5)
            self.assertAlmostEqual(m.finite_log([.75], 4, filtered), expected-2*log(1.5))
        self.assertTrue(exp(m.log_volume) > 0)


if __name__ == "__main__":
    main()
