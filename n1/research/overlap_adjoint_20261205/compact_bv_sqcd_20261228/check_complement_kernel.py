"""The first-variation corner calculation on actual Wilson links.

Here AP is canceled by -I flat central holonomy in the SU(2) fundamental.
The test is a flat index-zero derivative germ, not a topological existence test.
"""
from itertools import product
from pathlib import Path
from runpy import run_path
from unittest import TestCase, main

import numpy as np
from scipy.linalg import expm

op = run_path(str(Path(__file__).with_name("overlap.py")))
ga, G = op["GAMMA"], op["CHI"]
directions = list(product((0, 1), repeat=4))
coords = np.array(directions)
V = 16
I2 = np.eye(2)
zero = np.zeros((2, 2), complex)
rng = np.random.default_rng(3191)


def close(x, y=0., tol=5.e-9):
    np.testing.assert_allclose(x, y, rtol=tol, atol=tol)


def flip(e):
    r = np.eye(4)
    for i, x in enumerate(e):
        if x:
            r = r@G@ga[i]
    return r


def frame(e, sigma):
    v = (-1.)**(coords@e)
    f = np.eye(4)[:, :2] if sigma > 0 else np.eye(4)[:, 2:]
    return np.kron(v[:, None]/4, np.kron(flip(e)@f, I2))


def links(nu, X, delta):
    U = np.zeros((16, 4, 2, 2), complex)
    for i, x in enumerate(coords):
        for mu in range(4):
            U[i, mu] = (-1)**int(x[mu])*expm(delta*(-1)**int(x[nu])*X[mu])
    return U


def Dprime(nu, X, delta):
    r = op["realify"](links(nu, X, delta))
    d = op["overlap"](r, (2,)*4)[0]
    u = np.kron(np.eye(4*16), np.vstack((I2, -1j*I2)))/np.sqrt(2)
    return np.eye(8*16)-u.conj().T@d@u


def prediction(nu, X):
    A = np.zeros((128, 128), complex)
    for i, e in enumerate(coords[1:], 1):
        l = e.copy()
        l[nu] ^= 1
        j = directions.index(tuple(l))
        if not j:
            continue
        d = np.zeros((8, 8), complex)
        for mu in range(4):
            if mu != nu:
                d += (-1)**int(e[mu])*np.kron(ga[mu], X[mu])
        s, t = (-1.)**(coords@l), (-1.)**(coords@e)
        A -= np.kron(np.outer(s, t)/V, d)/(2*(sum(e)+sum(l))-2)
    return A


class Complement(TestCase):
    def test_corner_compactness_symbol(self):
        for e in coords:
            R = flip(e)
            for j in range(4):
                close(R.conj().T@ga[j]@R, (-1.)**e[j]*ga[j])
            close(R.conj().T@G@R, (-1.)**e.sum()*G)
        D = Dprime(0, [zero]*4, 0.)
        close(D, np.kron(np.ones((V, V))/V, np.eye(8)))
        # There are fifteen zeros per original spin and complex color.
        self.assertEqual(np.linalg.matrix_rank(D, tol=1.e-8), 8)

    def test_transverse_derivative(self):
        for nu in range(4):
            X = [zero]*4
            X[(nu+1) % 4] = np.diag([1j, -1j])
            h = 4.e-5
            D = (Dprime(nu, X, h)-Dprime(nu, X, -h))/(2*h)
            pred = prediction(nu, X)
            for sigma in [-1, 1]:
                E = np.hstack([frame(e, sigma) for e in coords[1:]])
                close(E.conj().T@E, np.eye(60))
                old = E.conj().T@D@E
                close(old, E.conj().T@pred@E)
                sv = np.linalg.svd(old, compute_uv=False)
                self.assertEqual(np.count_nonzero(sv>1.e-7), 14*4)
                self.assertGreater(sv[55], .075)
                l = directions.index(tuple(np.eye(4, dtype=int)[nu]))-1
                close(old[:, 4*l:4*l+4])
                # Sign derivative is measured on the whole sampled subspace.
                close(old@old.conj().T, (E.conj().T@pred@E)@(E.conj().T@pred@E).conj().T)

    def test_three_spin_directions(self):
        for nu in range(4):
            for sigma in [-1, 1]:
                w = np.eye(4)[:, :2] if sigma > 0 else np.eye(4)[:, 2:]
                generators = np.array([w.T@ga[nu]@g@w for mu, g in enumerate(ga) if mu != nu])
                close(generators+generators.conj().swapaxes(-1, -2))
                close(np.trace(generators, axis1=-2, axis2=-1))
                close(np.einsum("aij,bij->ab", generators.conj(), generators), 2*np.eye(3))
                for d in range(2, 9):
                    z = rng.normal(size=(2*d,))+1j*rng.normal(size=(2*d,))
                    z /= np.linalg.norm(z)
                    values = [abs(z.conj()@np.kron(x, y)@z) for x in generators
                              for y in op["su_generators"](d)]
                    self.assertGreater(np.linalg.norm(values), .3)


if __name__ == "__main__":
    main()
