"""Direct checks of (6)-(10) in higgs_soft.md on a charged residual slice."""
from itertools import combinations
from pathlib import Path
from runpy import run_path
from unittest import TestCase, main

import numpy as np
from scipy.linalg import expm

flt = run_path(str(Path(__file__).with_name("higgs_filter.py")))
op = flt["op"]
e = np.eye(4)


def X(i, j):
    return np.kron(np.eye(2), np.outer(e[i], e[j])-np.outer(e[j], e[i]))


g = np.array([X(i, 3) for i in range(3)]+[X(i, j) for i, j in combinations(range(3), 2)])
w = np.eye(8)[3]
T = np.eye(8)[:, :3]
normal = np.eye(8)[:, 3:]
L = T.T@(g[:3]@w).T
jump = expm(.79*g[-1])
broken = np.array([.12, -.48, .17])
D = np.array([.48, -.17, .8])
D2 = np.array([-.5, .72, .61])
v = np.array([.3j, 1., 0., 0., 1.2j])
du = np.array([.5, .4+.11j, .3, -.27, .16j])
dv = np.array([-.13, .2, .1j, .32, .71j])


def mu(u):
    return op["moment"](u[None, :], g)[0]


def close(x, t=0., tol=2e-10):
    np.testing.assert_allclose(x, t, atol=tol, rtol=tol)


def solve(u, d, R):
    J = T.T@(g[:3]@(R*w+u.real)).T
    return np.linalg.solve(2*J.T, d-mu(u)[:3])


def site(u, d, R):
    return R*w+u+1j*T@solve(u, d, R)


def chart(q, R):
    d = np.tensordot(q[:3], g[:3], axes=1)
    phi = site(normal@(q[3:8]+1j*q[8:13]), q[-3:], R)
    x = expm(d)@phi
    return np.r_[x.real, x.imag]


def geometry(s):
    M = np.sqrt(s)
    R = s*M
    u = normal@(s*v+du)
    b = normal@(s*v+dv)
    a = site(u, D, R)
    y = site(b, D2, R)
    rot = expm(np.tensordot(broken, g[:3], axes=1)/R)
    return M, R, u, b, a, y, rot


class Soft(TestCase):
    def test_exact_jacobian(self):
        close(L, np.eye(3))
        q = np.r_[np.zeros(3), du.real, du.imag, D]
        for R in [4., 8., 19.]:
            for p in [q, q*.32]:
                e16 = np.eye(16)*5e-5
                J = np.stack([(chart(p+x, R)-chart(p-x, R))/1e-4 for x in e16])
                close(abs(np.linalg.det(J)), 2**-3, 1.e-8)

    def test_charged_direction(self):
        close(mu(normal@v)[3:])
        self.assertGreater(np.linalg.norm(mu(normal@v)[:3]), 1.)
        close(jump@normal@v, normal@v)
        slow = []
        for s in [64., 256., 1024., 4096., 16384.]:
            M, R, u, b, a, y, rot = geometry(s)
            close(mu(a)[:3], D, 1.e-6)
            close(mu(y)[:3], D2, 1.e-6)
            close(mu(a)[3:], mu(u)[3:])
            close(mu(y)[3:], mu(b)[3:])
            c = T@solve(u, D, R)
            cb = T@solve(b, D2, R)
            self.assertGreater(np.linalg.norm(c), .8*M)
            self.assertLess(np.linalg.norm(jump@cb-c)*M, 2.)
            kin = rot@jump@y-a
            expected = T@L@broken+jump@b-u
            slow.append(np.linalg.norm(kin-expected))
            self.assertLess(abs(np.linalg.norm(a-R*w)**2/s**2
                                -np.linalg.norm(u)**2/s**2)*M**2, 3.)
            # Basis direction 23 fixes the large part of v. Its unsuppressed
            # singular row must still see only a small c correction.
            for A in g[3:]:
                ratio = M*np.linalg.norm(A@c)/(1+np.linalg.norm(A@normal@(s*v)))
                self.assertLess(ratio, 2.)
        self.assertGreater(slow[-1]*128, .001)
        self.assertTrue(all(x>1.8*y for x, y in zip(slow[:-1], slow[1:], strict=True)))

    def test_filter_and_row_comparison(self):
        # Divide the three broken rows by R and the residual rows according
        # to the real singular axes at the root before comparing Yukawa maps.
        old = 100.
        for s in [256., 1024., 4096., 16384.]:
            M, R, u, _, a, _, _ = geometry(s)
            Y = 1j*(a.conj()@g)
            mass = np.block([[np.zeros((6, 6)), Y], [Y.T, np.zeros((8, 8))]])
            B = flt["mass_filter"](mass, np.sqrt((s*R)**2-1))
            ideal = np.diag([0]*3+[1]*3+[0]*3+[1]*5)
            close(B@B, B)
            close(np.trace(B), 8.)
            V = (g[3:]@(s*normal@v)).T
            gram = (V.conj().T@V).real
            close(gram, np.diag([s*s, s*s, 0.]))
            scale = np.r_[[1/R]*3, [1/(1+s)]*2, 1.]
            Yn = scale[:, None]*Y
            Yn0 = 1j*np.vstack((w@g[:3], scale[3:, None]*(u.conj()@g[3:])))
            err = np.linalg.norm(B-ideal)+np.linalg.norm(Yn-Yn0)
            self.assertLess(M*err, 15.)
            self.assertLess(err, old/1.7)
            old = err

    def test_ghost_term_scaling(self):
        # Noncommuting broken entries of omega need a nonzero residual bracket.
        for s in [16., 256., 4096.]:
            _, R, u, *_ = geometry(s)
            J = T.T@(g[:3]@(R*w+u.real)).T
            a, b = np.linalg.inv(J).T[:2]
            x, y = (np.tensordot(c, g[:3], axes=1) for c in (a, b))
            close((x@y-y@x)*(R+u[3].real)**2, -g[3])
            self.assertLess(s*np.linalg.norm(x@y-y@x)*np.sqrt(s), 1.)


if __name__ == "__main__":
    main()
