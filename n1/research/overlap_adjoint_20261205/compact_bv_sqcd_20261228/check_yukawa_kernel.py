"""Two-Casimir argument of yukawa_kernel.md, a finite matrix test."""
from pathlib import Path
from runpy import run_path
from unittest import TestCase, main

import numpy as np

op = run_path(str(Path(__file__).with_name("overlap.py")))
s1, s2, s3 = op["_pauli"]


def close(x, y=0.):
    np.testing.assert_allclose(x, y, rtol=5.e-11, atol=5.e-11)


def bracket(a, b):
    return a@b-b@a


def generators(d):
    f = op["su_generators"](d)
    ad = -2*np.einsum("kij,abji->akb", f,
                      f[:, None]@f[None, :]-f[None, :]@f[:, None])
    close(ad.imag)
    return ad.real, f


def casimir(s, t, g):
    return -sum(bracket(np.kron(s, a), np.kron(t, a)) for a in g)


class KernelPair(TestCase):
    def test_chiral_spin(self):
        for start in [0, 2]:
            x = [np.ravel((a@b)[start:start+2, start:start+2])
                 for a in op["GAMMA"] for b in op["GAMMA"]]
            self.assertEqual(np.linalg.matrix_rank(x), 4)

    def test_separation(self):
        for d in [2, 3, 4, 5]:
            for g, c in zip(generators(d), (d, (d*d-1)/(2*d))):
                n = g.shape[-1]
                A, B = casimir(s1, s2, g), casimir(s2, s3, g)
                close(A, c*np.kron(bracket(s1, s2), np.eye(n)))
                close(B, c*np.kron(bracket(s2, s3), np.eye(n)))
                Q = bracket(A, B)
                C = bracket(bracket(s1, s2), bracket(s2, s3))
                close(Q, c*c*np.kron(C, np.eye(n)))
                linear = casimir(bracket(s1, s2), bracket(s2, s3), g)
                f = (d*d-1)/(2*d)
                picked = (Q-f*linear)/(d*(d-f))
                close(picked, np.kron(C, np.eye(n)) if c == d else 0.)

    def test_yukawa_intertwiner(self):
        for d in [2, 3, 4]:
            ad, f = generators(d)
            for a, g in enumerate(f):
                for i, T in enumerate(f):
                    close(bracket(g, T), np.einsum("a,aij->ij", ad[a, :, i], f))

    def test_pseudoreal(self):
        J = 1j*s2
        for T in op["su_generators"](2):
            close(J@T.conj(), T@J)
            close(T.T@J+J@T)
        close(J@J.conj(), -np.eye(2))


if __name__ == "__main__":
    main()
