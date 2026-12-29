"""Bilinear identities, constraints and rank drops for extended_planes.md."""
from itertools import combinations, combinations_with_replacement
from pathlib import Path
from runpy import run_path
from unittest import TestCase, main

import numpy as np

a = run_path(str(Path(__file__).with_name("extended_auxiliary.py")))
cl = a["cl"]
S = a["S"]
sigma = cl["lower"]
frames = [a[key]() for key in ("four", "eight", "nine", "four_full")]


def rank_bound(mat):
    """Exact lower bound on complex rank for Gaussian dyadics, i -> 16 mod 257."""
    w = mat*64
    if not (np.all(w.real == w.real.round()) and np.all(w.imag == w.imag.round())):
        raise ValueError("matrix outside fixed test denominators")
    x = (w.real.astype(np.int64)+16*w.imag.astype(np.int64)) % 257
    k = 0
    for j in range(x.shape[1]):
        found = np.flatnonzero(x[k:, j])
        if not len(found):
            continue
        i = k+found[0]
        x[[i, k]] = x[[k, i]]
        x[k, j:] = x[k, j:]*pow(int(x[k, j]), -1, 257) % 257
        k += 1
        rows = np.flatnonzero(x[k:, j])+k
        x[rows, j:] = (x[rows, j:]-x[rows, j, None]*x[k-1, j:]) % 257
    return k


def linear_columns(L):
    """Equations on every entry of w with (Lu)^T sigma_A w(u)=0."""
    size, variables = L.shape
    p = (L.T@sigma[:, :size, :size])[:, :, :, None, None]*np.eye(variables)
    rows = (p+p.swapaxes(1, 3)).transpose(0, 1, 3, 2, 4)
    return rows.reshape(-1, size*variables)


def products():
    # A composition algebra in the native Clifford basis.
    u = np.eye(16, dtype=complex)
    y = u[0]-u[3]
    minus = np.stack([w for i in range(4)
                      for w in (u[4*i]-u[4*i+3], 1j*(u[4*i]+u[4*i+3]))])
    C = a["transverse"]()
    # x0 = C[0] y. Identifications G(t)y and C[0] on the minus half.
    B = C@y
    to_minus = (B@S@C[0]@minus.T/2)@minus
    left = B@S@C@to_minus.T/2
    return left, left.transpose(2, 1, 0)


class Extended(TestCase):
    def test_all_ghost_pairs(self):
        tests = 0
        for L, R in frames:
            size, m = L.shape
            T = sigma[:, :size, :size]
            for i, j in combinations_with_replacement(range(m), 2):
                u = np.eye(m)[i]+np.eye(m)[j]
                z, N = a["coefficient"]((L, R), u)
                v, M = cl["closure"](np.pad(z, (0, 16-size)))
                self.assertFalse(np.any(z@T@N))
                self.assertFalse(np.any(N@N.T-M[:size, :size]))
                self.assertFalse(np.any(N.T@T@N+(cl["inverse"]@v)[:, None, None]
                                        *np.eye(len(R))))
                tests += 1
        self.assertEqual(tests, 101)

    def test_linear_constraints(self):
        for L, R in frames:
            mat = linear_columns(L)
            cols = R.reshape(len(R), -1).T
            self.assertFalse(np.any(mat@cols))
            self.assertEqual(rank_bound(cols), len(R))
            self.assertEqual(rank_bound(mat), L.size-len(R))
        self.assertEqual(rank_bound(linear_columns(np.eye(16))), 256)
        # Five ghosts containing the standard N=1 spinor cannot retain seven.
        for j in range(4, 16):
            L = np.eye(16)[:, [0, 1, 2, 3, j]]
            self.assertGreater(rank_bound(linear_columns(L)), L.size-7)

    def test_frame(self):
        I = np.eye(16)
        v = np.eye(10)[3]-1j*np.eye(10)[2]
        form = np.einsum("a,aij->ij", v, sigma)
        self.assertEqual(rank_bound(form), 8)
        L, R = frames[2]
        self.assertFalse(np.any(form@L[:, :-1]))
        y = L[:, -1]
        self.assertEqual(y@form@y, 4)
        # The four-ghost inclusion has nondegenerate projection to both halves.
        J = S@(1j*sigma[2])
        for sign in [-1, 1]:
            P = (I+sign*J)/2
            self.assertEqual(rank_bound((P.T@S@P)[:4, :4]), 2)
        # A pure point and a nonpure point on the very same ghost plane.
        for j, rank in ((0, 1), (-1, 7)):
            z, N = a["coefficient"]((L, R), np.eye(9)[j])
            v, M = cl["closure"](z)
            self.assertEqual(rank_bound(M), rank)
            self.assertFalse(np.any(N@N.T-M))
            self.assertEqual(np.any(v), rank == 7)
            if rank == 1:
                self.assertGreater(rank_bound(N), 1)

    def test_associator_and_null_ideals(self):
        left, right = products()
        I = np.eye(8)
        self.assertTrue(np.array_equal(left[0], I))
        self.assertTrue(np.array_equal(right[0], I))
        for L in (left, right):
            self.assertFalse(np.any(L[1:]+L[1:].transpose(0, 2, 1)))
            self.assertFalse(np.any(L[:, None].transpose(0, 1, 3, 2)@L[None, :]
                                    +L[None, :].transpose(0, 1, 3, 2)@L[:, None]
                                    -2*I[:, :, None, None]*I))
        skew = list(left[1:])+[left[i]@left[j] for i, j in combinations(range(1, 8), 2)]
        rows = np.stack(skew).reshape(28, -1)
        self.assertFalse(np.any(rows@rows.T-8*np.eye(28)))
        # Totally isotropic plane. No complex conjugation in orthogonality.
        Y = I[:4]+1j*I[4:]
        hyper = []
        for y in Y:
            Ly = np.einsum("a,aij->ij", y, left)
            Ry = np.einsum("a,aij->ij", y, right)
            K = Ly.T
            self.assertEqual(rank_bound(K), 4)
            self.assertFalse(np.any(K@K.T))
            terms = np.stack([np.einsum("a,aji->ij", w, left)@v
                              for w, v in combinations(K, 2)])
            self.assertEqual(rank_bound(terms), 3)
            subspace = np.vstack([I[0], Ry.T])
            self.assertEqual(rank_bound(subspace), 5)
            self.assertFalse(np.any(terms@subspace.T))
            hyper.append(subspace)
        for s, t in combinations(hyper, 2):
            self.assertEqual(rank_bound(np.vstack([s[1:], t[1:]])), 6)
            self.assertGreaterEqual(rank_bound(np.vstack([s, t])), 6)


if __name__ == "__main__":
    main()
