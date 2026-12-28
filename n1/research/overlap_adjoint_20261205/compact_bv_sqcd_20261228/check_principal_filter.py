"""Principal compact subgroups, nonreal tangent, and saturated source forms."""
from pathlib import Path
from runpy import run_path
from unittest import TestCase, main

import numpy as np
from scipy.linalg import expm, null_space

root = Path(__file__).parent
op = run_path(str(root/"overlap.py"))
flt = run_path(str(root/"principal_filter.py"))
so5 = flt["so5"]
skew = flt["skew"]
pairs = flt["pairs"]
z = np.zeros((2, 5), complex)
z[0, 0], z[1, 1] = 1., 1j
fixed = np.array([0, 1, 5, 6])
bg = np.diag([i == (0, 1) for i in pairs]).astype(float)
bw = np.zeros((10, 10))
bw[fixed, fixed] = 1
shape = (2,)*4
V = int(np.prod(shape))
d0 = op["overlap"](np.ones((V, 4, 1, 1)), shape)[0]


def close(x, target=0., tol=4e-10):
    np.testing.assert_allclose(x, target, atol=tol, rtol=tol)


def logpf(a):
    p, w = op["log_pfaffian"](a)
    close(p, 1.)
    return w


def color(a, d):
    return np.kron(a, np.eye(d))


def lift(u, volume=V):
    return np.kron(np.eye(volume), np.kron(np.diag([1, 1, 0, 0]), u)
                   + np.kron(np.diag([0, 0, 1, 1]), u.conj()))


def remaining(d, n, u, B):
    """Set saturated L columns to zero. Use remaining L and all chi as coordinates."""
    D = op["spin_lift"](op["C"], V, n)
    R = np.kron(np.eye(4*V), B)
    Q = np.hstack((lift(u), -R))
    a = Q.T@D@d@Q
    a[-len(d):, -len(d):] -= D
    return a


class Principal(TestCase):
    def test_orbit(self):
        t = np.array([(z@a.T).ravel() for a in skew]).T
        close((z.conj().ravel()@t))
        close((t.conj().T@t).imag)
        self.assertEqual(np.linalg.matrix_rank(t), 7)
        self.assertEqual(null_space(t.conj().T).shape[1], 3)
        self.assertEqual(np.linalg.matrix_rank(np.hstack((t, t.conj()))), 8)
        self.assertEqual(np.linalg.matrix_rank(t[fixed]), 1)
        self.assertEqual(np.linalg.matrix_rank(t[fixed].T@t[fixed].conj()), 1)
        close(t[fixed].T@t[fixed])

    def test_covariance_and_growth(self):
        rng = np.random.default_rng(20486)
        g = expm(np.tensordot(rng.normal(size=10), skew, axes=1))
        gw = np.kron(np.eye(2), g)
        gg = .5*np.einsum("aij,bij->ab", skew, g@skew@g.T)
        for j, p in enumerate(so5(.1*z)):
            close(p, np.eye(10))
        off = rng.normal(size=z.shape)+1j*rng.normal(size=z.shape)
        old = 1.
        for s in (400., 1600., 6400.):
            phi = s*z+off
            q, r = so5(phi, np.sqrt(s))
            q1, r1 = so5(phi@g.T, np.sqrt(s))
            close(q1, gg@q@gg.T)
            close(r1, gw@r@gw.T)
            close(q@q, q)
            close(r@r, r)
            err = np.linalg.norm(q-bg)+np.linalg.norm(r-bw)
            self.assertLess(err, old/3)
            old = err
        self.assertGreater(old, .00001)

    def test_complex_chiral_source(self):
        # SO(5) two fixed vectors in the upper plane leave 4 fixed coordinates.
        t = (z@skew[0].T).ravel()[fixed]
        u = null_space(t.conj()[None, :])
        self.assertEqual(u.shape, (4, 3))
        self.assertGreater(np.linalg.norm(u.T@u-np.eye(3)), .5)
        D = color(d0, 4)
        a = remaining(D, 4, u, np.eye(4))
        C = op["spin_lift"](op["C"], V, 1)
        w0, w1 = logpf(C@d0), logpf(C@(np.eye(len(d0))-d0))
        close(logpf(a), 3*w0+w1)
        # Inverse block on surviving summed columns.
        m = 3*len(d0)
        close(np.linalg.inv(a)[:m, :m],
              color((np.linalg.inv(d0)-np.eye(len(d0)))@np.linalg.inv(C), 3))
        # Without the algebraic partner a chiral rotation of the normal columns
        # would in general change the free propagator.
        bad = lift(u).T@color(C@d0, 4)@lift(u)
        self.assertGreater(np.linalg.norm(bad-color(C@d0, 3)), 1.)

    def test_original_and_modified(self):
        def compare(angle):
            # The two broken doublets of SO(3) vectors have identical real hops.
            rotation = expm(angle*skew[-1])[2:, 2:]
            dg = op["overlap"](np.tile(rotation, (V, 4, 1, 1)), shape)[0]
            one = np.eye(len(dg))
            empty = np.zeros((3, 0))
            projected = remaining(dg, 3, empty, np.zeros((3, 3)))
            unmodified = remaining(dg, 3, empty, np.eye(3))
            c = op["spin_lift"](op["C"], V, 3)
            close(logpf(projected), 0.)
            close(logpf(unmodified), logpf(c@(one-dg)))
            # One gluino block plus one matter block for each of the two copies.
            return 4*logpf(unmodified)
        self.assertGreater(abs(compare(.58)-compare(0.)), .5)

    def test_all_ranks(self):
        # Auxiliary check of the finite covariant list at rank 0,1,2,3,4.
        for r, adj, wfix in [(0, 0, 0), (1, 0, 1), (2, 1, 2), (3, 4, 3), (4, 10, 5)]:
            if r == 0:
                q = flt["projected"](100., np.empty((0, 5)), [])
                close(q, np.zeros_like(q))
                continue
            v = 1.e5*np.eye(5)[:4]
            v[r:] = 0.
            q, w = so5(v[:2]+1j*v[2:])
            close(np.trace(q), adj)
            close(np.trace(w), 2*wfix)


if __name__ == "__main__":
    main()
