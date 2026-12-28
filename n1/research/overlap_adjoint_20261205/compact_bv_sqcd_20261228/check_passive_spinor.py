"""Single-slot spin, flat columns and finite scalar fit in passive_spinor.md."""
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
from runpy import run_path
from unittest import TestCase, main

import numpy as np

ref = run_path(str(Path(__file__).with_name("higgs.py")))
gamma = ref["gamma"]
planes = list(combinations(range(4), 2))


def signed_rotations():
    """Quarter-turn generators close to the determinant-one signed group."""
    generators = []
    for i, j in planes:
        m = np.eye(4, dtype=int)
        m[i, i] = m[j, j] = 0
        m[j, i], m[i, j] = -1, 1
        S = (np.eye(4)+gamma[i]@gamma[j])/np.sqrt(2)
        generators.append((m, S))
    group = {}
    new = [(np.eye(4, dtype=int), np.eye(4, dtype=complex))]
    while new:
        r, s = new.pop()
        if r.tobytes() in group:
            continue
        group[r.tobytes()] = r, s
        new += [(R@r, U@s) for R, U in generators]
    return list(group.values())


def wedge(r):
    return np.array([[r[i, k]*r[j, l]-r[i, l]*r[j, k] for k, l in planes]
                     for i, j in planes])


def weights(L, count):
    one = np.ones(L, dtype=object)
    w = np.array([1], dtype=object)
    for _ in range(count):
        w = np.convolve(w, one)
    return {k-len(w)//2: F(a, L**count) for k, a in enumerate(w)}


def transform(v, L, p):
    return {(v-k)//L: a for k, a in p.items() if not (v-k) % L}


def pair_distance(x, y):
    return sum(abs(x.get(k, 0)-y.get(k, 0)) for k in set(x) | set(y))


class Passive(TestCase):
    def test_proper_group(self):
        rotations = signed_rotations()
        self.assertEqual(len(rotations), 192)
        # Hom(Lambda^2 tensor S_sigma, S_tau) is center-even, so one
        # representative of the spin cover above each rotation suffices.
        for r, s in rotations:
            np.testing.assert_allclose(
                s@gamma@s.conj().T, np.einsum("ij,jkl->ikl", r.T, gamma),
                atol=2.e-13)
        for out, slot in product([slice(0, 2), slice(2, 4)], repeat=2):
            reynolds = np.zeros((24, 24), dtype=complex)
            for r, s in rotations:
                reynolds += np.kron(wedge(r), np.kron(s[out, out], s[slot, slot].conj()))
            reynolds /= len(rotations)
            expected = int(out == slot)
            P = ref["wedges"][:, out, slot].reshape(-1)
            self.assertEqual(np.linalg.matrix_rank(reynolds, 1.e-11), expected)
            np.testing.assert_allclose(reynolds, np.outer(P, P.conj())/12., atol=3.e-13)

    def test_boxes(self):
        for L in (3, 9, 27):
            for order in (2, 5, 6, 9):
                p = weights(L, order)
                for v in range(-2*L, 2*L):
                    x = transform(v, L, p)
                    y = transform(v+1, L, p)
                    self.assertEqual(sum(x.values()), F(1, L))
                    self.assertLessEqual(pair_distance(x, y), F(2, L*L))
                    # Four-dimensional factorization, column before L^(3/2).
                    self.assertEqual(sum(x.values())**4, F(1, L**4))
                    self.assertLessEqual(pair_distance(x, y)/L**3, F(2, L**5))
                    self.assertEqual(sum(i*a for i, a in x.items()), F(v, L**2))
            raw = weights(L, 1)
            x = transform(L//2, L, raw)
            y = transform(L//2+1, L, raw)
            self.assertEqual(pair_distance(x, y), F(2, L))
            self.assertGreater(pair_distance(x, y), F(2, L*L))

    def test_fixed_sites(self):
        # A curvature times an external slot of the wrong chirality on an odd
        # displacement has zero constant reading. Its absolute site sum need not.
        for L in (3, 9, 27):
            p = weights(L, 5)
            va = transform(1, L, p)
            vb = transform(-1, L, p)
            self.assertEqual(sum(va.values())-sum(vb.values()), 0)
            self.assertGreater(pair_distance(va, vb), 0)
            self.assertLessEqual(L*pair_distance(va, vb), F(4, L))

    def test_regenerated_scalar(self):
        # A sequence of rational two-mode transfers, with a true coupling
        # from the poor mode back into the reading at every step.
        levels = 11
        A = {levels: (F(1), F(0))}
        G = {levels: (F(1, 1237), F(3, 4))}
        mu, e, factor = {}, {}, {levels: F(1)}

        def step(k, w):
            p, r = w
            z = F(1, 3**(1+k % 2))
            return z*p+z**3*r/7, z*p/9+z**3*r/5

        def residual(w, a):
            return F(0), w[1]-w[0]*a[1]

        for k in reversed(range(1, levels+1)):
            x = step(k, A[k])
            mu[k] = x[0]
            factor[k-1] = factor[k]*mu[k]
            A[k-1] = x[0]/mu[k], x[1]/mu[k]
            G[k-1] = step(k, G[k])
            e[k] = step(k, residual(G[k], A[k]))[0]
            self.assertNotEqual(e[k], 0)
            self.assertEqual(G[k-1][0], mu[k]*G[k][0]+e[k])
        theta = G[0][0]/factor[0]
        self.assertEqual(theta, G[levels][0]+sum(e[k]/factor[k-1] for k in e))
        self.assertNotEqual(theta, G[levels][0])
        for k in range(levels+1):
            tail = sum(e[i]/factor[i-1] for i in range(1, k+1))
            self.assertEqual(G[k][0]-factor[k]*theta, -factor[k]*tail)
        self.assertLess(abs(theta-G[levels][0]), F(1, 81))


if __name__ == "__main__":
    main()
