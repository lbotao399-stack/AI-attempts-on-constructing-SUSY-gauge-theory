"""Twisted chain homotopy, cyclic coloring and signed lifts of component_blocks.md."""
from collections import defaultdict
from functools import cache
from itertools import product
from pathlib import Path
from runpy import run_path
from unittest import TestCase, main

import numpy as np

ref = run_path(str(Path(__file__).with_name("flux_cochains.py")))
d, P, T, tree = (ref[s] for s in ("differential", "replicate", "coarse", "tree_correction"))
same = np.testing.assert_array_equal


@cache
def word(x, cyclic):
    n = len(x)
    if not n:
        return 1
    if any(x[j] == x[j+1] for j in range(n-1)) or (cyclic and x[-1] == x[0]):
        return 0
    if cyclic and n == 2:
        return 2
    return sum(word(x[:i]+x[i+1:], cyclic) for i in range(n))


def proper(n):
    if not n:
        yield ()
    else:
        for x in proper(n-1):
            for t in range(4):
                if not x or x[-1] != t:
                    yield x+(t,)


def many(f, A, *args):
    return np.array([f(x, *args) for x in A])


def corr_power(A, k):
    # The monodromy S(x,y)=(y,-x) has order four over Z/4.
    for _ in range(k % 4):
        A = np.stack((A[1], -A[0]), axis=0)
    return A % 4


def lift(A):
    n = A.shape[-1]
    out = np.empty((*A.shape[:2],)+(4*n,)*4, dtype=np.int64)
    copies = [corr_power(A, k) for k in range(4)]
    for x in product(range(4), repeat=4):
        out[(slice(None), slice(None))+tuple(slice(i*n, (i+1)*n) for i in x)] = (
            copies[(x[0]+x[1]) % 4])
    return out


def descended(A):
    n = A.shape[-1]//4
    for i in range(4):
        same(np.roll(A, -n, axis=i+2), corr_power(A, int(i < 2)))


class ComponentBlocks(TestCase):
    def test_cycle_restrictions(self):
        # Two separated runs. Compare exact masses with the product of
        # the two *open* laws, for several different full cycle lengths.
        for n in range(5, 9):
            lengths = (2, n-4)
            a, b = lengths
            xx = list(proper(a))
            yy = list(proper(b))
            masses = defaultdict(int)
            for u in proper(n):
                masses[u[:a], u[a+1:a+1+b]] += word(u, True)
            total = sum(masses.values())
            scale = (sum(word(x, False) for x in xx)
                     * sum(word(y, False) for y in yy))
            for x, y in product(xx, yy):
                self.assertEqual(masses[x, y]*scale, total*word(x, False)*word(y, False))
            print("cycle", n, "runs", lengths, "mass", total)

    def test_signed_cover(self):
        n, L = 3, 3
        rng = np.random.default_rng(12031)
        B = np.zeros((2, 6)+(n,)*4, dtype=np.int64)
        B[0, 0, -1, -1] = 1
        B[:, 5, :, :, -1, -1] = 2
        v = lift(rng.integers(4, size=(2, 4)+(n,)*4))
        B = (lift(B)+many(d, v, 1, 4)) % 4
        same(many(d, B, 2, 4), 0)
        C = many(T, B, 2, L, 4)
        same(many(d, C, 2, 4), 0)
        for A in (v, B, C):
            descended(A)
        for order in ((0, 1, 2, 3), (3, 2, 0, 1)):
            c = many(tree, B, L, 4, order)
            descended(c)
            same(many(T, c, 1, L, 4), 0)
            same(many(d, c, 1, 4), (B-many(P, C, 2, L, 4)) % 4)
        print("signed sheet action, base and cover periods", n, 4*n)

    def test_paths(self):
        # An arbitrary color array over a 3-cycle of sheets. The diagram
        # sign is at the sheet wrap. The base spin is AP on all axes.
        rng = np.random.default_rng(314)
        n, sheets = 4, 3
        shift = (1, 1, 0, 2)
        maps = rng.normal(size=(4, sheets)+(n,)*4+(2, 2))
        maps, _ = np.linalg.qr(maps)
        vec = rng.normal(size=(sheets,)+(n,)*4+(2,))
        x = (0, 1, 0, 3)
        basis = np.array([1, -1])
        for i in range(4):
            # Base matrix on both spin signs and the three copies.
            W = np.zeros((6, 6))
            for j in range(sheets):
                k, y = divmod(j+shift[i], sheets)
                W[2*j:2*j+2, 2*y:2*y+2] = -np.diag(basis**k)
            np.testing.assert_array_equal(W@W.T, np.eye(6))
            self.assertEqual(np.count_nonzero(W), 6)
        for _ in range(100):
            w = rng.integers(4, size=47)
            p = list(x)
            H = np.eye(6)
            for i in w:
                block = np.zeros((6, 6))
                for j in range(sheets):
                    U = maps[(i, j)+tuple(p)]
                    k, y = (0, j)
                    if p[i] == n-1:
                        k, y = divmod(j+shift[i], sheets)
                        U = -U@np.diag(basis**k)
                    block[2*j:2*j+2, 2*y:2*y+2] = U
                p[i] = (p[i]+1) % n
                H = H@block
            base = H@vec[(slice(None),)+tuple(p)].ravel()
            for j in range(sheets):
                pos = np.array(x)
                R = np.eye(2)
                for i in w:
                    deck = (pos//n)@shift+j
                    k, y = divmod(deck, sheets)
                    U = maps[(i, y)+tuple(pos % n)]
                    pos[i] += 1
                    l = ((pos//n)@shift+j)//sheets
                    R = R@U@np.diag(basis**(l-k))
                dest = ((pos//n)@shift+j) % sheets
                cover = (-1)**int((pos//n).sum())*R@vec[(dest,)+tuple(pos % n)]
                np.testing.assert_allclose(base[2*j:2*j+2], cover, atol=1e-13, rtol=0)


if __name__ == "__main__":
    main()
