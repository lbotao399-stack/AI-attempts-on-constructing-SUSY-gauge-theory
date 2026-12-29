"""Tests on exact zero-mode blocks, ordered probabilities and scalar moments."""
from itertools import combinations, permutations
from math import factorial
import os
from pathlib import Path
from runpy import run_path
import unittest

for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"

import numpy as np
import sympy as sy
from scipy.linalg import block_diag, expm

api = run_path(str(Path(__file__).with_name("chiral_sectors.py")))
pf = run_path(str(Path(__file__).with_name("overlap.py")))["log_pfaffian"]


def j(n):
    return np.kron(np.eye(n), [[0, 1], [-1, 0]])


def rotation(n, rng):
    z = rng.normal(size=(2*n, 2*n))+1j*rng.normal(size=(2*n, 2*n))
    y = (z+j(n) @ z.conj() @ j(n).T)/2
    return expm(y-y.conj().T)


def model(n, k, ell, rng):
    """Quaternionic overlap circle with k plus and ell minus zero pairs."""
    one = np.eye(4*n)
    c = block_diag(-j(n), j(n))
    gamma = np.diag([1]*(2*n)+[-1]*(2*n))
    v = one.copy()
    v[:2*k, :2*k] *= -1
    v[2*n:2*n+2*ell, 2*n:2*n+2*ell] *= -1
    for i in range(n-max(k, ell)):
        a = 2*n-2*i-2
        b = a+2*n
        theta = rng.uniform(0.1, 2.75)
        ids = [a, a+1, b, b+1]
        v[np.ix_(ids, ids)] = np.kron([[np.cos(theta), np.sin(theta)],
                                        [-np.sin(theta), np.cos(theta)]], np.eye(2))
    p, m = rotation(n, rng), rotation(n, rng)
    u = block_diag(p, m)
    d = u @ ((one+v)/2) @ u.conj().T
    np.testing.assert_allclose((c @ d).T, -c @ d, atol=1e-13)
    np.testing.assert_allclose(gamma @ d+d @ gamma, 2*d @ gamma @ d, atol=1e-13)
    assert abs(np.trace(gamma @ (one-d))-2*(k-ell)) < 1e-12
    return d, c, p[:, :2*k], m[:, :2*ell]


def integral(c, d, u):
    # Evaluate via the entire summed-letter skew matrix before removing the auxiliary.
    m = c @ np.diag(np.repeat(u, 2))
    a = np.block([[c @ d + m, m], [m, -c + m]])
    phase, logabs = pf(a)
    return phase*np.exp(logabs)


class Chiral(unittest.TestCase):
    def test_singular_integrand(self):
        rng = np.random.default_rng(40317)
        n = 6
        for k, ell in ((0, 0), (1, 0), (0, 3), (2, 0), (3, 0), (6, 0), (2, 2), (3, 1)):
            d, c, p, m = model(n, k, ell, rng)
            sv = np.linalg.svd(d, compute_uv=False)
            pred = np.prod(sv[:4*n-2*k-2*ell])**0.5
            for positive, e, excess in [(True, p, ell), (False, m, k)]:
                for x in [np.ones(n), np.zeros(n), rng.uniform(-1, 2, n), rng.uniform(0, 1, n)]:
                    z = np.zeros(n)
                    u = np.r_[x, z] if positive else np.r_[z, x]
                    actual = integral(c, d, u)
                    expected = 0. if excess else pred*api["generating"](e, x)
                    self.assertLess(abs(actual-expected), 3.e-11*(1+abs(expected)))

    def test_sampler_and_moments(self):
        rng = np.random.default_rng(90517)
        for n, k in [(5, 1), (6, 2), (5, 3), (6, 4)]:
            frame = rotation(n, rng)[:, :2*k]
            f = rng.uniform(-1, 2, (k, n))
            total, prod, second = 0., 0., 0.
            for subset in combinations(range(n), k):
                picks = [2*i+a for i in subset for a in (0, 1)]
                value = abs(np.linalg.det(frame[picks]))
                total += value
                for seq in permutations(subset):
                    e = frame.copy()
                    prob = 1.
                    for x in seq:
                        prob *= api["next_line"](e)[x]
                        e = api["after_line"](e, x)
                    self.assertAlmostEqual(prob, value/factorial(k), places=12)
                    prod += prob*np.prod(f[range(k), seq])
                    if k >= 2:
                        second += prob*f[0, seq[0]]*f[1, seq[1]]
            self.assertAlmostEqual(total, 1., places=12)
            self.assertAlmostEqual(api["mixed"](frame, f), prod, places=11)
            if k >= 2:
                h, q = [api["compress"](frame, fi) for fi in f[:2]]
                expect = ((np.trace(h)*np.trace(q)/4-np.trace(h @ q)/2)/(k*(k-1)))
                self.assertLess(abs(second-expect), 1e-12)
            # Deterministic seed, no statistical pass threshold.
            self.assertEqual(len(set(api["sample"](frame, rng))), k)
            self.assertRaises(ValueError, api["check_frame"], frame[:, :-1])
            self.assertRaises(ValueError, api["next_line"], frame[:, :0])
            self.assertEqual(api["mixed"](frame[:, :0], []), 1.)

    def test_scalar_projection(self):
        # Finite-order cutoff (1-s)^4 suffices for the moment test.
        for n in (1, 2, 4, 8, 12):
            def moment(k):
                return (sy.factorial(n+k-1)*sy.factorial(4)/
                        (sy.factorial(n-1)*sy.factorial(n+k+4)))
            g = sy.Matrix(2*n+1, 2*n+1, lambda a, b: moment(a+b))
            coeff = g.inv()[:, 0]
            self.assertEqual(g*coeff, sy.eye(2*n+1)[:, 0])
            self.assertNotEqual(sum(c*moment(2*n+1+i) for i, c in enumerate(coeff)), 0)
            self.assertTrue(any(c < 0 for c in coeff))


if __name__ == "__main__":
    unittest.main()
