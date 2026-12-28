"""Finite tests for connected_groups.md, with nonproduct flux embeddings."""
from itertools import product
from pathlib import Path
from runpy import run_path
import unittest

import numpy as np

spin = run_path(str(Path(__file__).with_name("overlap.py")))
g, C = spin["GAMMA"], spin["C"]


def characters(n):
    v = np.array(list(product(range(n), repeat=3)))
    return v, np.exp((2j*np.pi/n) * (v@v.T % n))


def random_blocks(rng, n, fibers):
    v, fourier = characters(n)
    weights = rng.random((len(v), len(v), fibers))
    weights += weights[:, (-v[:, 0] % n)*n**2+(-v[:, 1] % n)*n+(-v[:, 2] % n)]
    weights[:, 0] += 3*len(v)
    mass = rng.random((len(v), 1, fibers))
    mass[0] = 1
    weights *= mass/weights.sum(axis=1, keepdims=True)
    spec = (fourier @ weights).real
    return weights, spec


class TestConnected(unittest.TestCase):
    def test_spin(self):
        S = (C@g[3])[:2, 2:]
        eye = np.eye(2)
        self.assertTrue(np.array_equal(S@S, -eye))
        for v in g:
            t = (v@np.linalg.inv(C))[:2, 2:]
            k = (C@v)[:2, 2:]
            self.assertTrue(np.array_equal(S@k@S.T, t))
            self.assertTrue(np.array_equal(S@(k@S.T)@S.T, t@S.T))
        # q_* = S q_-, Q = S q_+, Qbar = -S q_-.
        self.assertTrue(np.array_equal(S@S, -S@(-S)))

    def test_quotients(self):
        rng = np.random.default_rng(1262)
        fibers = 7
        total = 0
        # (Gamma_0, p_1,...,p_l). Maps can have image smaller than
        # Gamma_j, can have nontrivial kernel and need not split.
        for orders, maps in [
                ((2,), [(2, (1,)), (2, (1,))]),
                ((3,), [(3, (1,)), (3, (-1,))]),
                ((2,), [(4, (2,)), (2, (0,))]),
                ((4,), [(4, (1,)), (2, (1,))]),
                ((2, 2), [(2, (1, 0)), (2, (0, 1)), (2, (1, 1))])]:
            rows = np.array(list(product(*(range(m) for m in orders))))
            triples = np.array(list(product(rows, repeat=3)))
            M = len(triples)
            # Compare the six-plane sum with the character selection
            # independently computed by pairing against generators.
            direct = np.ones((M, M, fibers))
            coeffs = np.zeros((1, 3, len(orders)), int)
            mass = np.ones((M, 1, fibers))
            nmax = max(n for n, _ in maps)
            for n, vec in maps:
                self.assertEqual(nmax % n, 0)
                m = (triples@vec % n)@np.array((n*n, n, 1))
                v, F = characters(n)
                Z, T = random_blocks(rng, n, fibers)
                self.assertLess(np.max(np.abs(F @ Z - T)), 2e-14)
                self.assertGreater(float(T.min()), 0.)
                direct *= T[m[:, None], m[None, :], :]
                pull = v[:, :, None] * np.array(vec) * (nmax//n)
                coeffs = (coeffs[:, None]+pull[None, :]).reshape(-1, 3, len(orders))
                mass = (mass[:, :, None, :]*Z[m, None, :, :]).reshape(M, -1, fibers)
            mask = np.all(coeffs % nmax == 0, axis=(1, 2))
            expect = direct.sum(axis=(0, 1))
            fourier = M*mass[:, mask].sum(axis=(0, 1))
            np.testing.assert_allclose(expect, fourier, rtol=5e-14, atol=1e-12)
            self.assertTrue(np.all(expect >= 1))
            self.assertTrue(np.all(expect <= M*M))
            self.assertGreater(int(mask.sum()), 1)
            self.assertTrue(np.all(fourier > M*mass[:, 0].sum(axis=0)))
            total += M*M
        print(total, "six-plane classes with", fibers, "vacuum weights each")

    def test_common_tensors(self):
        p = [np.array([[0., 1], [1, 0]]), np.array([[0., -1j], [1j, 0]]),
             np.diag([1., -1])]
        unit = np.eye(2)
        ann = (p[0]+1j*p[1])/2
        a = np.array([np.kron(ann, unit), np.kron(p[2], ann)])
        parity = np.kron(p[2], p[2])
        momenta = [(5, 3, 0, 4), (4, 0, -2, 1), (7, -1, 2, 3)]
        Q = np.zeros((2, 64, 64), complex)
        A = 2
        total = np.zeros((2, 2), complex)
        rows = []
        for i, ((E, *vec), b) in enumerate(zip(momenta, (3., 7., 2.), strict=True)):
            sym = E*unit+sum(v*x for v, x in zip(vec, p, strict=True))
            val, R = np.linalg.eigh(b*sym)
            L = (R*np.sqrt(val.clip(min=0))) @ R.conj().T
            pair = np.einsum("ij,jab->iab", L, a)
            term = np.array([np.kron(np.kron(np.eye(1) if i == 0 else
                                               (parity if i == 1 else np.kron(parity, parity)),
                                               y), np.eye(4**(2-i))) for y in pair])
            rows.append(term)
            Q += np.sqrt(A/b)*term
            total += A*sym
        for i, j in product(range(2), repeat=2):
            np.testing.assert_allclose(Q[i]@Q[j]+Q[j]@Q[i], 0, atol=1e-13)
            b = Q[j].conj().T
            np.testing.assert_allclose(Q[i]@b+b@Q[i], total[i, j]*np.eye(64), atol=1e-13)
        for left, right in zip(rows, rows[1:]):
            for x, y in product(left, right):
                np.testing.assert_allclose(x@y+y@x, 0, atol=1e-13)


if __name__ == "__main__":
    unittest.main()
