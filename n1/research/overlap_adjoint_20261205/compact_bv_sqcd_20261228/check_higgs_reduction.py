"""Principal and nonprincipal real partial Higgsing, with residual charge."""
from functools import lru_cache
from pathlib import Path
from runpy import run_path
from unittest import TestCase, main

import numpy as np
from scipy.linalg import expm

flt = run_path(str(Path(__file__).with_name("higgs_filter.py")))
op = flt["op"]
C = op["C"]
skew = np.array([np.cross(x, np.eye(3)).T for x in np.eye(3)])/2
generators = np.array([np.kron(np.eye(2), a) for a in skew])
light = np.array([2, 3, 4, 5])
reduced = generators[2:, light][:, :, light]
w = np.array([0., 0., 2., 0., 0., 0.])
L = np.array([a@w[:3] for a in skew[:2]]).T[:2]
shape = (2,)*4
V = int(np.prod(shape))
y = .55+.23j
rng = np.random.default_rng(7852)
u = .28*(rng.normal(size=(V, 4))+1j*rng.normal(size=(V, 4)))
b = .35*rng.normal(size=(V, 2))
X = .26*rng.normal(size=(V, 4, 2))
angle = rng.normal(size=(V, 4))*.001
h = expm(angle[..., None, None]*skew[2])
links = np.zeros((V, 4, 4, 4))
links[:, :, 1:, 1:] = h
links[:, :, 0, 0] = 1
mu = op["moment"]
dsmall = op["overlap"](links, shape)[0]
d1 = op["overlap"](np.ones((V, 4, 1, 1)), shape)[0]
basic = op["sqcd_matrix"](d1, dsmall, u, reduced, y)
base, base_log = op["log_pfaffian"](basic)


def insertion(M, F):
    N = len(F)
    B = np.block([[M, F.T], [-F, np.zeros((N, N))]])
    s, t = op["log_pfaffian"](B)
    return s*(-1)**(N*(N-1)//2)*np.exp(t-base_log)


def close(x, y0, tol=2e-9):
    np.testing.assert_allclose(x, y0, atol=tol, rtol=tol)


def data(R):
    phi = np.tile(R*w, (V, 1)).astype(complex)
    phi[:, :2] += 1j*b/R
    phi[:, light] += u
    adj = expm(np.einsum("...a,aij->...ij", X, skew[:2])/R)@h
    W = np.kron(np.eye(2), adj)
    return phi, adj, W


def ratio(F):
    s, t = op["log_pfaffian"](F)
    return s/base*np.exp(t-base_log-8*V*np.log(abs(y)))


@lru_cache(None)
def testpoint(R):
    phi, adj, W = data(R)
    dg, dw = (op["overlap"](link, shape)[0] for link in (adj, W))
    M, slots = flt["filtered"](dg, dw, phi, generators, y, broken=(0, 1), R=R)
    return M, slots, dg, dw


class Reduction(TestCase):
    def test_kinetic_and_moment(self):
        close(L@L.T, np.eye(2))
        close(np.linalg.norm(reduced), np.sqrt(.5))
        ur = np.zeros((V, 6), complex)
        ur[:, light] = u
        shift = mu(ur, generators)[:, :2]+2*b@L
        ib = np.zeros_like(ur)
        ib[:, :2] = 1j*b
        e1 = 0.
        for i in range(4):
            hy = np.kron(np.eye(2), h[:, i])
            X0 = np.einsum("xa,aij->xij", X[:, i], generators[:2])
            def shift_forward(vec):
                arr = np.roll(vec.reshape(*shape, 6), -1, axis=i).reshape(V, 6)
                return np.einsum("xij,xj->xi", hy, arr)
            F0 = shift_forward(ur)-ur+X0@w
            F1 = (shift_forward(ib)-ib
                  +np.einsum("xij,xj->xi", X0, shift_forward(ur)+.5*X0@w))
            e1 += 2*np.vdot(F0, F1).real
        rate = []
        for R in (130, 260, 520, 1040):
            phi, adj, W = data(R)
            m = mu(phi, generators)
            close(m[:, 2:], mu(u, reduced))
            e = op["kinetic"](W, shape, phi)
            e0 = op["kinetic"](links, shape, u)+np.linalg.norm(X)**2
            close(R*(m[:, :2]-shift), mu(ur+ib, generators)[:, :2]-mu(ur, generators)[:, :2])
            rate.append(abs(e-e0-e1/R))
        close(np.array(rate[:-1])/rate[1:], 4., .002)
        print("kinetic linear coefficient", e1, "quadratic errors", rate)

    def test_saturation(self):
        close(flt["cutoff"](np.array([0., 1., 1.5, 2., 3.])), [1, 1, .5, 0, 0])
        errors = []
        # A quark principal marking and a gluino pair are tested in separate
        # inserted words. Use augmented Pfaffians, also for the small theory.
        photons = np.array([0, 1])
        matter = np.array([1, 5])
        target = [insertion(basic, np.eye(len(basic))[ids])/base
                  for ids in (photons, matter+8*V)]
        self.assertGreater(min(map(abs, target)), .01)
        for R in (180, 720, 2880, 11520):
            A, slots, _, _ = testpoint(R)
            err = abs(ratio(A)-1)
            for j, ids in enumerate((3*photons+2, 6*(matter//4)+light[matter % 4])):
                start, S, B = slots[j]
                D = np.zeros((2, len(A)), complex)
                n = len(B)
                D[:, start:start+n] = np.eye(n)[ids]*S
                D[:, start+n:start+2*n] = -B[ids]
                val = insertion(A, D)/(base*abs(y)**(8*V))
                err += abs(val-target[j])
            errors.append(err)
        self.assertLess(errors[-1], 2e-3)
        self.assertTrue(all(hi > 3*lo for hi, lo in zip(errors[:-1], errors[1:], strict=True)))
        print("SO(3) x two vectors -> SO(2) with charge, spin errors", errors)

    def test_original(self):
        # A finite background and the ordinary summed-column prescription.
        R = 2880.
        A, _, dg, dw = testpoint(int(R))
        phi = data(R)[0]
        O, _ = flt["filtered"](dg, dw, phi, generators, y, broken=(0, 1), R=R,
                                original=True)
        D = op["overlap"](h[:, :, :2, :2], shape)[0]
        C0 = op["spin_lift"](C, V, 2)
        s, logpf = op["log_pfaffian"](C0@(np.eye(len(D))-D))
        phase, logpf_full = op["log_pfaffian"](O)
        phase0, logpf0 = op["log_pfaffian"](A)
        extra = logpf_full-logpf0-2*logpf
        self.assertLess(abs(extra), .004)
        close(phase/phase0, s*s, .002)
        self.assertGreater(abs(2*logpf), 5.)
        print("unmodified vertex extra log Pf", 2*logpf, "residual", extra)

    def test_other_corners(self):
        # Side two, angle pi/2 on each bond, vector holonomy -1 on each axis.
        t = np.array([[0., 1.], [-1., 0.]])
        D = op["overlap"](np.tile(t, (V, 4, 1, 1)), shape)[0]
        eig = np.linalg.svd(np.eye(len(D))-D, compute_uv=False)
        self.assertEqual(int(np.sum(eig < 1e-10)), 15*8)
        close(eig[:8], 1.)


if __name__ == "__main__":
    main()
