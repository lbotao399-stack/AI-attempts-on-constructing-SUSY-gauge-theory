"""Finite tests for the open-box and microscopic law calculations.

The tests do not sample the interacting continuum law.  All incidence
matrices include one copy of each positively oriented edge and face.
"""
from itertools import combinations, product
import os
import unittest
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"

import numpy as np


def step(x, j, sign=1):
    y = list(x)
    y[j] += sign
    return tuple(y)


class Box:
    def __init__(self, sizes, origin=(0, 0, 0, 0)):
        self.lo = origin
        self.sizes = sizes
        self.v = list(product(*(range(a, a+h) for a, h in zip(origin, sizes, strict=True))))
        self.n = {x: i for i, x in enumerate(self.v)}
        self.e = [(x, j) for x in self.v for j in range(4) if step(x, j) in self.n]
        self.i = {e: i for i, e in enumerate(self.e)}
        self.f = [(x, j, k) for x in self.v for j, k in combinations(range(4), 2)
                  if (x, j) in self.i and (x, k) in self.i]
        self.j = {f: j for j, f in enumerate(self.f)}
        self.B = np.zeros((len(self.f), len(self.e)), dtype=int)
        self.d = np.zeros((len(self.e), len(self.v)), dtype=int)
        for i, (x, j) in enumerate(self.e):
            self.d[i, self.n[x]] = -1
            self.d[i, self.n[step(x, j)]] = 1
        self.plaq = []
        for i, (x, j, k) in enumerate(self.f):
            loop = [(self.i[x, j], 1), (self.i[step(x, j), k], 1),
                    (self.i[step(x, k), j], -1), (self.i[x, k], -1)]
            for e, s in loop:
                self.B[i, e] = s
            self.plaq.append(loop)

    def tree(self, root, order=range(4)):
        paths, t = {}, set()
        a = np.zeros((len(self.v), len(self.e)), dtype=int)
        for x in self.v:
            y = root
            paths[x] = []
            for j in order:
                while y[j] != x[j]:
                    s = 1 if x[j] > y[j] else -1
                    z = step(y, j, s)
                    e = self.i[(y if s == 1 else z, j)]
                    paths[x].append((e, s))
                    t.add(e)
                    a[self.n[x], e] += s
                    y = z
        assert len(t) == len(self.v)-1
        self.paths = paths
        self.R = np.eye(len(self.e), dtype=int)-self.d @ a
        self.free = [i for i in range(len(self.e)) if i not in t]
        return self.R

    def loops(self, patch):
        for e in patch.free:
            x, j = patch.e[e]
            rev = [(a, -s) for a, s in reversed(patch.paths[step(x, j)])]
            path = patch.paths[x]+[(e, 1)]+rev
            yield self.i[x, j], [(self.i[patch.e[a]], s) for a, s in path]

    def orth(self):
        q, r = np.linalg.qr(self.B[:, self.free])
        assert np.min(abs(np.diag(r))) > 0.001
        return q


def expo(x):
    """Quaternionic SU(2) exponential."""
    r = np.linalg.norm(x, axis=-1)
    return np.column_stack((np.cos(r), x*np.sinc(r[:, None]/np.pi)))


def walk(u, path):
    q = np.array([1., 0., 0., 0.])
    for e, s in path:
        w, x, y, z = u[e]
        a, b, c, d = q
        q = np.array([a*w-s*(b*x+c*y+d*z), b*w+s*(a*x+c*z-d*y),
                      c*w+s*(a*y+d*x-b*z), d*w+s*(a*z+b*y-c*x)])
    return q


def logarithm(q):
    r = np.linalg.norm(q[1:])
    return q[1:]*np.arctan2(r, q[0])/r if r else q[1:]


def periodic_covariance(patch, n):
    """Periodic Fourier comparison, excluding constant harmonic curvatures."""
    q = np.exp((2j*np.pi/n)*np.arange(n))-1
    modes = np.array(list(product(range(n), repeat=4)))[1:]
    v = q[modes]
    rows = []
    for x, j, k in patch.f:
        a = np.zeros_like(v)
        a[:, k], a[:, j] = v[:, j], -v[:, k]
        phase = np.exp((2j*np.pi/n)*(modes @ x))
        rows.append((a*(phase/np.linalg.norm(v, axis=1))[:, None]).ravel())
    m = np.array(rows)
    return (m @ m.conj().T).real/n**4


class Checks(unittest.TestCase):
    def test_tree(self):
        b = Box((3,)*4)
        rng = np.random.default_rng(29)
        b.tree(b.lo)
        np.testing.assert_array_equal(b.B @ b.d, 0)
        np.testing.assert_array_equal(b.R @ b.d, 0)
        np.testing.assert_array_equal(b.B @ b.R, b.B)
        a = b.free
        r = b.R
        b.tree((2, 0, 1, 2), (3, 1, 0, 2))
        change = b.R[b.free][:, a]
        inverse = r[a][:, b.free]
        np.testing.assert_array_equal(change @ inverse, np.eye(len(a), dtype=int))
        self.assertEqual(len(a), 3*3**4-4*3**3+1)
        np.testing.assert_allclose(np.linalg.slogdet(change)[1], 0, atol=1.e-10)
        x = rng.normal(size=(len(b.e), 7))
        y = b.B @ x
        norms = []
        for root in b.v:
            z = b.tree(root) @ x
            norms.append(np.sum(z**2, axis=0))
            np.testing.assert_allclose(b.B @ z, y, atol=1.e-12)
        self.assertTrue((np.mean(norms, axis=0) <= 3*3**2*np.sum(y*y, axis=0)).all())

    def test_coordinates(self):
        # Two disjoint patches.  Some patch chords must be box tree edges.
        b = Box((4, 2, 2, 2))
        r = b.tree((1, 1, 0, 1), (3, 2, 1, 0)).astype(float)
        loops = []
        for j in (0, 2):
            a = Box((2,)*4, (j, 0, 0, 0))
            a.tree(a.lo)
            loops.extend(b.loops(a))
        self.assertTrue(any(e not in b.free for e, _ in loops))
        rows = np.zeros((len(loops), len(b.e)))
        for row, (_, path) in zip(rows, loops, strict=True):
            for e, s in path:
                row[e] += s
        rng = np.random.default_rng(651)
        init = rng.normal(size=(len(b.free), 3))

        def convert(v, detail=False):
            x = np.zeros((len(b.e), 3))
            x[b.free] = v
            u = expo(x)
            vals = np.array([logarithm(walk(u, path)) for _, path in loops])
            corr = np.zeros_like(x)
            corr[[e for e, _ in loops]] = vals-rows @ x
            y = x+r @ corr
            if detail:
                np.testing.assert_allclose(rows @ y, vals, atol=2.e-15)
                np.testing.assert_allclose(r @ y, y, atol=2.e-15)
                chords = np.array([walk(u, p) for p in b.plaq])
                chords[:, 0] -= 1
                rel = np.linalg.norm(chords[:, 1:]-b.B @ y)/np.linalg.norm(chords)
                return np.linalg.norm(corr), rel
            return y[b.free].ravel()

        big = convert(.002*init, True)
        small = convert(.001*init, True)
        np.testing.assert_allclose(np.divide(big, small), [4., 2.], rtol=.01)
        v = .001*init
        eye = np.eye(v.size)
        def diff(unit):
            h = 2.e-7
            w = h*unit.reshape(v.shape)
            return (convert(v+w)-convert(v-w))/(2*h)
        jac = np.column_stack([diff(unit) for unit in eye])
        err = np.linalg.norm(jac-eye, np.inf)
        self.assertLess(err, .25)
        sign, logdet = np.linalg.slogdet(jac)
        self.assertEqual(sign, 1)
        self.assertLess(abs(logdet), -v.size*np.log1p(-err))

    def test_restrictions(self):
        b = Box((4, 3, 3, 3))
        b.tree(b.lo)
        q = b.orth()
        rng = np.random.default_rng(742)
        gram = np.zeros((q.shape[1],)*2)
        lower = 1.
        tests = []
        for j in (0, 2):
            a = Box((2,)*4, (j, 0, 0, 0))
            a.tree(a.lo)
            p = a.orth()
            w = q[[b.j[f] for f in a.f]]
            np.testing.assert_allclose(p @ p.T @ w, w, atol=1.e-12)
            z = p.T @ w
            cov = z @ z.T
            per = periodic_covariance(a, 6)
            np.testing.assert_allclose(np.diag(per), (1.-6.**-4)/2., atol=1.e-12)
            np.testing.assert_allclose(p @ p.T @ per, per, atol=1.e-12)
            self.assertGreater(np.linalg.eigvalsh(cov-p.T @ per @ p)[0], -1.e-11)
            spec = np.linalg.eigvalsh(cov)
            self.assertLess(spec[-1], 1.00000001)
            lower = min(lower, spec[0])
            normed = np.linalg.solve(np.linalg.cholesky(cov), z)
            gram += normed.T @ normed
            tests.append(normed)
        self.assertGreater(lower, 0.05)
        self.assertLessEqual(np.linalg.eigvalsh(gram)[-1], 1/lower+1.e-11)
        # Entropy of restrictions of a correlated Gaussian relative to white.
        h = rng.normal(size=(len(gram), 5))
        shift = rng.normal(size=len(gram))
        def entropy(projection):
            v = projection @ h
            t = np.linalg.eigvalsh(v.T @ v)
            return .5*(np.sum((projection @ shift)**2)+np.sum(t-np.log1p(t)))
        self.assertLessEqual(sum(map(entropy, tests)), entropy(np.eye(len(gram)))/lower)


if __name__ == "__main__":
    unittest.main()
