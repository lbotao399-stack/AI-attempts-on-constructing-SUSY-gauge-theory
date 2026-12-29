"""Nonsplit lift, nonabelian temporal projection and spin channels."""
from functools import cache
from itertools import permutations, product
from unittest import TestCase, main

import numpy as np

# Finite analogue G = Q8 x D8 x S3, H = Z(Q8) x C4 x 1.
# Q8 words (-1)^c i^a j^b, D8 words r^k s^e, and a permutation p.
one = (0, 1, 2)
H = tuple((c, 0, 0, k, 0, one) for c, k in product(range(2), range(4)))
F = tuple(product(range(2), range(2), range(2), permutations(one)))
spatial = tuple((c, 1, 0, k, 1, one) for c, k in product(range(2), range(4)))


def mul(x, y):
    c, a, b, k, e, p = x
    z, u, v, l, h, q = y
    return ((c+z+b*u+a*u+b*v) % 2, a ^ u, b ^ v, (k+(-1)**e*l) % 4, e ^ h,
            tuple(p[i] for i in q))


def inv(x):
    c, a, b, k, e, p = x
    return ((c+a+b+a*b) % 2, a, b, (-(-1)**e*k) % 4, e,
            tuple(p.index(i) for i in one))


def pr(x):
    return x[1], x[2], x[4], x[5]


def lift(f, twist=False):
    a, b, e, p = f
    return 0, a, b, (a*b+e * (p[0] != 0)) if twist else 0, e, p


def signed_channels(x):
    _, a, _, k, e, p = x
    M = np.linalg.matrix_power(np.array([[0, -1], [1, 0]]), k)@np.diag([1, (-1)**e])
    # Two separate occurrences in a channel list, with different color blocks.
    return np.kron(M, np.eye(3, dtype=int)[:, p]), (-1)**a*M


@cache
def unitary(x):
    y = [spatial.index(mul(mul(x, u), inv(x))) for u in spatial]
    gram = np.eye(len(spatial), dtype=int)[:, y]
    return np.kron(gram, np.kron(*signed_channels(x)))


def matrix_gram(j, v):
    return v.conj().T@j@v


class Temporal(TestCase):
    def test_descent(self):
        gauge = sum(unitary(h) for h in H)/len(H)
        same = np.testing.assert_array_equal
        same(gauge@gauge, gauge)
        self.assertTrue(0 < np.trace(gauge) < len(gauge))
        rng = np.random.default_rng(4071)
        z = rng.normal(size=(len(gauge), 4))+1j*rng.normal(size=(len(gauge), 4))
        v = gauge@z
        # The quaternion element j changes the spatial lift of i to -i.
        j = lift((0, 1, 0, one))
        i = spatial[0]
        self.assertNotEqual(mul(j, i), mul(i, j))
        self.assertEqual(pr(mul(j, i)), pr(mul(i, j)))
        self.assertNotEqual(np.linalg.norm(unitary(j)@v-v), 0)
        self.assertTrue(any(np.any(unitary(lift(f)) != unitary(lift(f, True))) for f in F))
        ms = {}
        outside = 0
        for f in F:
            x = lift(f, True)
            D = unitary(x)
            same(D@gauge, gauge@D)
            same(D@gauge, unitary(lift(f))@gauge)
            same(unitary(inv(x)), D.T)
            ms[f] = matrix_gram(D, v)
            for g in F:
                y = lift(g, True)
                h = mul(x, y)
                projected = unitary(lift(pr(h), True))
                same(D@unitary(y), unitary(h))
                if np.any(unitary(h) != projected):
                    outside += 1
                same(unitary(h)@gauge, projected@gauge)
        self.assertGreater(outside, 0)
        # Full positive kernel, including all mixed X,Y and f,g.
        blocks = np.block([[ms[pr(mul(inv(lift(f)), lift(g)))] for g in F] for f in F])
        sample = np.hstack([unitary(lift(f))@v for f in F])
        np.testing.assert_allclose(blocks, sample.conj().T@sample, atol=5e-12, rtol=0)
        # Noncommuting permutation representation of the temporal centralizer.
        rho = [np.eye(3)[:, f[-1]] for f in F]
        mat = sum(np.kron(ms[f], p) for f, p in zip(F, rho, strict=True))/len(F)
        self.assertLess(np.max(np.abs(mat-mat.conj().T)), 1e-12)
        self.assertGreater(np.linalg.eigvalsh(mat).min(), -1e-12)
        avg = sum(ms.values())/len(ms)
        self.assertGreater(np.linalg.eigvalsh(avg).min(), -1e-12)
        print("temporal elements", len(F), "gauge invariant dimension", int(np.trace(gauge)),
              "changed products before projection", outside)

    def test_cut_channels(self):
        g4 = np.kron(np.array([[0, 1], [1, 0]]), np.eye(2))
        chir = np.diag([1, 1, -1, -1])
        R = g4@chir
        for f in F:
            q = lift(f, True)
            U = signed_channels(q)[0]
            for sign in (-1, 1):  # entry and AP exit
                V = (np.eye(4)+sign*g4)/2
                color = U if sign > 0 else np.eye(len(U))
                left = np.kron(R@V, np.eye(len(color)))
                right = np.kron(V, np.eye(len(color)))
                minus_plus = -left@np.kron(np.eye(4), color)@right.T
                np.testing.assert_array_equal(minus_plus, sign*np.kron(chir@V, color))
                np.testing.assert_array_equal(minus_plus.T, sign*np.kron(V@chir, color.T))


if __name__ == "__main__":
    main()
