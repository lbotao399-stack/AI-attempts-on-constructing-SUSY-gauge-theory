"""Finite extension, multiplicity and torsor tests of component_sum.md."""
from itertools import combinations, product
from math import prod
from pathlib import Path
from runpy import run_path
from unittest import TestCase, main

import numpy as np
from sympy import Matrix

ref = run_path(str(Path(__file__).with_name("component_data.py")))
TwistedTorus, coboundary = ref["TwistedTorus"], ref["coboundary"]


def quat(p, q):
    """Normal form (-1)^c i^a j^b."""
    c, a, b = p
    z, x, y = q
    return (c+z+b*x+a*x+b*y) % 2, a ^ x, b ^ y


def direct_vectors(C, k):
    return np.array(list(product(*(range(i) for i in C.orders(k)))), dtype=np.int64)


def images(C, k, X):
    A = np.array(C.d(k), dtype=np.int64).reshape(len(C.orders(k+1)), len(C.orders(k)))
    return X@A.T % np.array(C.orders(k+1), dtype=np.int64)


def as_set(x):
    return set(map(tuple, x))


class Components(TestCase):
    def test_direct_cochains(self):
        swap = [[0, 1], [1, 0]]
        tri = [[0, 1], [1, 1]]
        I = [[1, 0], [0, 1]]
        for C in (TwistedTorus(()), TwistedTorus((2,)), TwistedTorus((3,), [[[-1]]]*4),
                  TwistedTorus((4,), [[[x]] for x in [-1, 1, -1, 1]]),
                  TwistedTorus((2, 2), [swap, I, I, swap]),
                  TwistedTorus((2, 2), [tri, I, tri, I])):
            euler = [1, 1]
            for k in range(5):
                src = direct_vectors(C, k)
                values = images(C, k, src)
                cycles = as_set(src[~np.any(values, axis=1)])
                boundaries = as_set(images(C, k-1, direct_vectors(C, k-1)))
                self.assertTrue(boundaries <= cycles)
                reps, count = list(C.classes(k)), C.size(k)
                self.assertEqual(count*len(boundaries), len(cycles))
                self.assertEqual(len(set(reps)), count)
                restored = {tuple((x+y) % m for x, y, m in zip(a, b, C.orders(k), strict=True))
                            for a in reps for b in boundaries}
                self.assertEqual(restored, cycles)
                euler[k % 2] *= count
                if k == 2:
                    self.assertEqual(C.relative_count(), len(boundaries))
                    self.assertEqual(C.relative_count()*count, len(cycles))
                    # Compare affine consistency against every degree-three RHS.
                    image = as_set(values)
                    for t in direct_vectors(C, k+1):
                        y = C.affine(list(map(int, t)))
                        self.assertEqual(y is not None, tuple(t) in image)
                        if y is not None:
                            self.assertEqual(C.reduce(C.d(k)*Matrix(len(y), 1, y), k+1),
                                             tuple(t))
            self.assertEqual(*euler)
            print(C.moduli, "orders", [C.size(k) for k in range(5)],
                  "relative count", C.relative_count())

    def test_arithmetic_and_actions(self):
        # Direct product of trivial mod 2 with a conjugating mod 9 sector.
        C = TwistedTorus((2, 9), [[[1, 0], [0, -1]]]*4)
        self.assertEqual(C.relative_count(), 9**3)
        self.assertEqual(C.quotient(2)[0], (2,)*6)
        # Mixed cyclic lengths, non-split coordinate action.
        A = [[1, 1], [0, 1]]
        C = TwistedTorus((2, 4), [A]*4)
        self.assertEqual(C.size(0), 4)
        self.assertEqual(C.size(4), 4)
        self.assertEqual(C.relative_count()*C.size(2), 4**3*8**3)
        for B in ([[1, 0], [1, 1]], [[1, 0], [0, 2]]):
            with self.assertRaises(ValueError):
                TwistedTorus((2, 4), [B]*4)
        with self.assertRaises(ValueError):
            TwistedTorus((3, 3), [[[0, 1], [1, 0]], A, A, A])

    def test_quaternion_extension(self):
        Q = list(product(range(2), repeat=3))
        for x, y, z in product(Q, repeat=3):
            self.assertEqual(quat(quat(x, y), z), quat(x, quat(y, z)))
        count = 0
        for a in product(Q, repeat=4):
            delta = [quat(a[i], a[j])[0] ^ quat(a[j], a[i])[0]
                     for i, j in combinations(range(4), 2)]
            symp = [(a[i][1]*a[j][2]-a[i][2]*a[j][1]) % 2
                    for i, j in combinations(range(4), 2)]
            self.assertEqual(delta, symp)
            if not any(delta):
                count += 1
        # Common axis in Q8/{+-1}, or constant zero tuple, times 2^4 lifts.
        self.assertEqual(count, (1+3*15)*16)
        acts = [Matrix([[v]]) for v in (1, 1, -1, 1)]
        omega = Matrix([1, 0, 0, 0, 0, 0])
        defect = coboundary(acts, 2)*omega
        self.assertEqual(list(defect), [-2, 0, 0, 0])
        C = TwistedTorus((2,), acts)
        self.assertIsNone(C.affine([-int(x)//2 for x in defect]))
        for b in product(range(2), repeat=6):
            self.assertTrue(any(x % 4 for x in coboundary(acts, 2)*(omega+2*Matrix(b))))
        self.assertEqual(TwistedTorus((3,), acts).relative_count(), 27)

    def test_affine_torsor(self):
        C = TwistedTorus((4,), [[[x]] for x in (-1, 1, 1, 1)])
        target = (0, 2, 2, 0)
        reps = list(C.classes(target=target))
        self.assertEqual(len(reps), C.size(2))
        for b in reps:
            self.assertEqual(C.reduce(C.d(2)*Matrix(b), 3), target)
        self.assertIsNone(C.affine((0, 2, 2, 1)))
        self.assertEqual(prod(C.quotient(2)[0]), 64)


if __name__ == "__main__":
    main()
