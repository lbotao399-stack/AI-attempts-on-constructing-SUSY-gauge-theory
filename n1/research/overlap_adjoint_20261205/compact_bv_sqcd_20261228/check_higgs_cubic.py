"""Large regular background for three adjoints with commutator superpotential."""
from pathlib import Path
from runpy import run_path
from unittest import TestCase, main

import numpy as np
from scipy.linalg import block_diag

root = Path(__file__).resolve().parent
hf = run_path(str(root/"higgs_filter.py"))
op = hf["op"]
x = run_path(str(root/"extended_abelian.py"))
G, C = op["CHI"], op["C"]
plus = (np.eye(4)+G)/2
T = np.array([np.cross(a, np.eye(3)).T/2 for a in np.eye(3)])
T9 = np.array([np.kron(np.eye(3), t) for t in T])
y = .47
lam = 2j*y
N = 2
rng = np.random.default_rng(4529)
w = np.zeros((3, 3))
w[0, 2] = 2
u = np.zeros((N, 3, 3), complex)
u[:, :, 2] = rng.normal(size=(N, 3))+1j*rng.normal(size=(N, 3))
c = np.zeros_like(u)
c[:, 0, :2] = 1j*rng.normal(size=(N, 2))
c[:, 1:, :2] = rng.normal(size=(N, 2, 2))+1j*rng.normal(size=(N, 2, 2))


def hessian(phi):
    f = np.zeros((9, 9), complex)
    for i in range(3):
        j, k = (i+1) % 3, (i+2) % 3
        f[3*j:3*j+3, 3*k:3*k+3] = -lam*np.einsum("a,aij->ij", phi[i], T)
    return f+f.T


def grad(phi):
    return lam*np.cross(np.roll(phi, -1, axis=1), np.roll(phi, -2, axis=1))/2


def mass(phi):
    a = y*np.einsum("j,aij->ai", phi.ravel().conj(), -1j*T9)
    return np.block([[np.zeros((3, 3)), a], [a.T, hessian(phi)/2]])


def sign_pair(z):
    """Real central skew derivative on a two-site AP line, gamma4 symbol."""
    V = np.array([[0., 1.], [-1., 0.]])
    return (np.eye(8)*(1+np.cos(z))+np.kron(V, op["GAMMA"][3])*np.sin(z))/2


def logpf(D):
    c0 = op["spin_lift"](C, N, 1)
    return op["log_pfaffian"](c0@D)[1]


def coupled(R, original=False):
    phi = R*w+u+c/R
    mass_sites = []
    filter_sites = []
    for p in phi:
        M = mass(p)
        B = np.eye(12) if original else hf["mass_filter"](M, np.linalg.norm(p))
        mass_sites.append(np.kron(op["CP"], M)+np.kron(op["CM"], M.conj()))
        filter_sites.append(np.kron(plus, B)+np.kron(np.eye(4)-plus, B.conj()))
    F = block_diag(*filter_sites)
    Y = block_diag(*mass_sites)
    c0 = op["spin_lift"](C, N, 12)
    D = np.kron(sign_pair(1.4), np.eye(12))
    K = c0@D
    scale = np.ones(12)
    scale[:2] = 1/R
    scale[[6, 7, 9, 10]] = 1/np.sqrt(R)
    a = np.tile(scale, 4*N)
    k0 = (K+Y)*a[:, None]*a
    k1 = -a[:, None]*(K@F)
    A = np.block([[k0, k1], [-k1.T, F.T@K@F-c0]])
    return op["log_pfaffian"](A)


class Cubic(TestCase):
    def test_mass(self):
        A = hessian(w)
        slots = [3, 4, 6, 7]
        np.testing.assert_allclose(A, A.T)
        self.assertEqual(np.linalg.matrix_rank(A), 4)
        self.assertEqual(np.linalg.matrix_rank(mass(w)), 8)
        err = []
        for R in (100, 200, 400):
            a = grad(R*w+u+c/R)
            goal = np.einsum("ij,xj->xi", A, c.reshape(N, 9)).reshape(N, 3, 3)
            err.append(np.linalg.norm(a-goal))
        np.testing.assert_allclose(np.array(err[:-1])/err[1:], 2, atol=.025)
        a = np.linalg.det(A[np.ix_(slots, slots)])
        self.assertGreater(abs(a), .5)
        light_log = 4*logpf(sign_pair(1.4))
        predicted = N*(8*np.log(y)+2*np.log(abs(a)/16))+light_log
        expected = 8*logpf(np.eye(8)-sign_pair(1.4))
        for original in (False, True):
            values = []
            for R in (150., 2400., 38400., 614400.):
                phase, log = coupled(R, original)
                values.append(abs(np.exp(1j*np.angle(phase)+log-predicted
                                         -(expected if original else 0.))-1))
            self.assertLess(values[-1], 5e-5)
            self.assertLess(values[-1], values[0]/60)
            print("original column" if original else "filtered column", values)

    def test_central_ghost(self):
        # A real first scalar w has X01=X23. Two positive spin columns
        # therefore generate a nonzero element of the stabilizer algebra.
        z = np.zeros(16)
        z[0], z[5] = 1, 1
        V, _ = x["closure"](z)
        bg = V[4:]@x["scalar_columns"](w)
        np.testing.assert_array_equal(V[:4], 0)
        np.testing.assert_array_equal(bg[:2], 0)
        self.assertGreater(abs(bg[2]), 1.)
        rot = np.block([[np.array([[0., 1.], [-1., 0.]]), np.zeros((2, 1))],
                        [np.zeros((1, 2)), np.ones((1, 1))]])
        generator = bg[2]*T[2]
        np.testing.assert_array_equal(generator@rot-rot@generator, 0)
        self.assertGreater(np.linalg.norm(generator@rot-2*rot@generator), 1.)


if __name__ == "__main__":
    main()
