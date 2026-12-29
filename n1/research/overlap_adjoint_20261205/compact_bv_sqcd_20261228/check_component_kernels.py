"""Algebra, spin cuts and flat-mode saturations for component_kernels.md."""
from itertools import product
from pathlib import Path
from runpy import run_path
from unittest import TestCase, main

import numpy as np
from scipy.linalg import block_diag

op = run_path(str(Path(__file__).with_name("overlap.py")))
sigma = op["_pauli"]
eps = 1j*sigma[1]
I = np.eye(2)


def close(a, b=0.):
    np.testing.assert_allclose(a, b, rtol=3.e-10, atol=3.e-10)


def pf(b):
    phase, size = op["log_pfaffian"](b)
    return phase*np.exp(size)


def twist(shape, signs):
    links = np.ones((int(np.prod(shape)), 4, 1, 1))
    for x, position in enumerate(np.ndindex(*shape)):
        for mu, (k, n) in enumerate(zip(position, shape)):
            if k == n-1:
                links[x, mu] *= signs[mu]
    return links


class Twisted(TestCase):
    def test_q8_multiplicity(self):
        # SU(2) x Q8 acting on the tensor of quaternionic doublets.
        a, b, c = [1j*s for s in sigma]
        central = np.kron(-I, -I)
        close(central, np.eye(4))
        close(a@b@a.conj().T@b.conj().T, -I)
        lift1, lift2 = np.kron(a, a), np.kron(b, b)
        close(lift1@lift2, lift2@lift1)
        V = [I, a, b, c]
        conn = np.vstack([np.kron(y, I).ravel() for y in V])
        all_rows = np.vstack([np.kron(y, z).ravel() for y, z in product(V, repeat=2)])
        self.assertEqual(np.linalg.matrix_rank(conn), 4)
        self.assertEqual(np.linalg.matrix_rank(all_rows), 16)
        real = np.kron(eps, eps)
        close(real@real.conj(), np.eye(4))
        for t in all_rows.reshape(-1, 4, 4):
            close(t@real, real@t.conj())
        # A multiplicity covector alone loses two dimensions. Its
        # translates by the actual components detect the whole fiber.
        P = np.kron(I, [[1., 0.]])
        self.assertEqual(np.linalg.matrix_rank(P), 2)
        self.assertEqual(np.linalg.matrix_rank(np.vstack([P@np.kron(I, y) for y in V])), 4)

    def test_transverse_dual(self):
        gen = [1j*s/2 for s in sigma]
        for m in range(1, 12):
            k = (m+1)/2
            func = lambda T: -k*np.kron(T, I)+np.kron(I, T.conj())
            self.assertEqual(np.linalg.matrix_rank(np.vstack([func(a) for a in gen])), 4)
            close(func(1j*I), -(k+1)*1j*np.eye(4))
            for a, b in product(gen, repeat=2):
                comm = a@b-b@a
                close(func(a)@func(b)-func(b)@func(a)-func(comm),
                      (k*k+k)*np.kron(comm, I))

    def test_flat_character(self):
        shape = (2, 2, 2, 2)
        for signs in product([1, -1], repeat=4):
            D, _ = op["overlap"](twist(shape, signs), shape)
            n = int(np.sum(np.linalg.svd(D, compute_uv=False) < 1.e-10))
            self.assertEqual(n, 4 if all(z == -1 for z in signs) else 0)

    def test_positive_flat_response(self):
        shape = (4, 2, 2, 2)
        V = int(np.prod(shape))
        D, _ = op["overlap"](twist(shape, [-1]*4), shape)
        C = op["spin_lift"](op["C"], V, 1)
        E = np.kron(np.ones((V, 1))/np.sqrt(V), np.eye(4))
        P = E@E.T
        close(D@P)
        close(P@D)
        vals = np.linalg.svd(D, compute_uv=False)
        reference = np.sqrt(np.prod(vals[vals > 1.e-10]))
        self.assertGreater(reference, 0.)
        self.assertLess(reference, .999)
        free = block_diag(C@D, -C)
        close(pf(free))
        # Compute with the actual doubled skew action. The polar effect of
        # the auxiliary is retained when testing the two independent rows.
        def value(p, m):
            h = .5*((p+m)*np.eye(4)+(p-m)*op["CHI"])
            U = C@E@h@E.T
            return pf(free+np.block([[U, U], [U, U]]))
        for p, m in [(0., 1.), (1., 0.), (1., 1.), (.3, -.2), (1.2, 2.1)]:
            close(value(p, m), p*m*reference)
        # A second, independent extraction by the bordered skew formula.
        rows = np.hstack([E.T, E.T])
        phase, log = op["source_pfaffian"](free, rows)
        close(phase*np.exp(log)*pf(op["C"]), reference)

    def test_orbit_projector(self):
        swap = np.kron(np.array([[0, 1], [1, 0]]), np.eye(3))
        one = np.diag([1, 1, 1, 0, 0, 0])
        self.assertGreater(np.linalg.norm(swap@one-one@swap), 1.)
        orbit = one+swap@one@swap.T
        close(swap@orbit, orbit@swap)


if __name__ == "__main__":
    main()
