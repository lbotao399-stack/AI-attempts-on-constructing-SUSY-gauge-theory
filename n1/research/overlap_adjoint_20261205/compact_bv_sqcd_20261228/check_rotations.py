"""Finite checks for rotations.md and shared_paths.md. No RG estimate tested."""

from itertools import combinations, product
import os
from pathlib import Path
from runpy import run_path
import unittest

os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

import numpy as np
import sympy as sp

here = Path(__file__).resolve().parent
op = run_path(str(here / "overlap.py"))
old = run_path(str(here.parent / "check_overlap_breaking_rays_dec28.py"))
test = run_path(str(here / "check_overlap.py"))
close = test["close"]


def bracket(a, b):
    return a @ b - b @ a


def logarithmic_columns(n, s, seed):
    base = op["su_generators"](n)
    # One independent conjugation per column and path.
    h = test["random_su"](n, seed, 2, s.shape)
    r = h[..., None, :, :]
    images = r @ base @ r.conj().swapaxes(-1, -2)
    return base, images * s[..., None, None, None], images


def signed_read(links, row):
    value = np.eye(2, dtype=complex)
    for g, sign in zip(links, row):
        if sign:
            value = value @ (g if sign > 0 else g.conj().T)
    return value


def matrix_tensor(seq):
    value = np.eye(1)
    for x in seq:
        value = np.kron(value, x)
    return value


def read_derivative(links, row, e, x):
    # Differentiate the matrix product itself, with no logarithmic formula.
    if not row[e]:
        return np.zeros((2, 2), dtype=complex)
    cut = links.copy()
    cut[e] = x @ cut[e]
    return signed_read(cut, row)


def read_frame(links, signs):
    basis = 2*op["su_generators"](2)  # metric of Rotation
    steps = np.tile(np.eye(2, dtype=complex), (len(signs), 1, 1))
    cols = []
    for e, g in enumerate(links):
        blocks = []
        for i, sign in enumerate(signs[:, e]):
            if sign == -1:
                steps[i] = steps[i] @ g.conj().T
            blocks.append(sign*op["adjoint"](steps[i], basis/2))
            if sign == 1:
                steps[i] = steps[i] @ g
        cols.append(np.vstack(blocks))
    return cols, steps


class Rotations(unittest.TestCase):
    def test_signed_rank_and_torus(self):
        # The K2,2 route matrix is rank three, although four products differ.
        route = sp.Matrix([[1, 1, 0, 0], [1, 0, 0, 1],
                           [0, 1, 1, 0], [0, 0, 1, 1]])
        self.assertEqual(route.rank(), 3)
        self.assertEqual(route.T.nullspace(), [sp.Matrix([1, -1, -1, 1])])
        for s in [route, sp.Matrix([[1, 0], [0, 1], [1, 1]]),
                  sp.Matrix([[1, -1], [-1, 1], [1, 1], [-1, -1]])]:
            keep = s.rref()[1]
            short = s[:, list(keep)]
            self.assertEqual(s.T.nullspace(), short.T.nullspace())
            self.assertEqual(len(set(tuple(z) for z in short.tolist())), s.rows)
            # Independent check by a literal Lie closure in the three-dimensional basis.
            signs = short.tolist()
            h = [[old["O"][(3*i+7*e) % 24] for e in keep] for i in range(s.rows)]
            self.assertEqual(old["rank_closure"](signs, h), 3*s.rows)

    def test_casimir_sign_masks(self):
        rows = np.array([a for a in product((-1, 0, 1), repeat=2) if any(a)])
        for n in (2, 3, 4):
            g, cols, images = logarithmic_columns(n, rows, 12)
            rng = np.random.default_rng(n)
            coef = rng.normal(size=len(g))
            z = rng.normal(size=(len(rows), len(g))) @ g.reshape(len(g), n*n)
            z = z.reshape(len(rows), n, n)
            x = np.einsum("a,aij->ij", coef, g)
            for e in (0, 1):
                # -sum_a [D_e(t_a),D_e([t_a,X])] / c_A
                mixed = bracket(g, x)
                coord = 2*np.einsum("bij,aij->ab", g.conj(), mixed).real
                second = np.einsum("ab,sbij->saij", coord, cols[:, e])
                be = -bracket(cols[:, e], second).sum(axis=1)/n
                dx = np.einsum("a,saij->sij", coef, cols[:, e])
                for sign in (-1, 1):
                    mask = (rows[:, e] == sign)[:, None, None]
                    got = (be + sign*dx)/2
                    want = mask*np.einsum("a,saij->sij", coef, images[:, e])
                    close(got, want)
                    l = mask[:, None]*images[:, e]
                    twice = -bracket(l, bracket(l, z[:, None])).sum(axis=1)/n
                    close(twice, mask*z)

    def test_prefix_and_high_mode_identity(self):
        axes = 2*op["su_generators"](2)
        rng = np.random.default_rng(220)
        examples = (np.array([[1, 1, 0, 0], [1, 0, 0, 1],
                              [0, 1, 1, 0], [0, 0, 1, 1]]),
                    np.array([[1, -1], [-1, 1], [-1, -1]]))
        for s0 in examples:
            m = 12
            s = np.tile(s0, m)
            size = s.shape[0]
            unit = np.tile(np.eye(2, dtype=complex), (s.shape[1], 1, 1))
            base, _ = read_frame(unit, s)
            self.assertLess(np.linalg.matrix_rank(np.hstack(base)), 3*size)
            choices = np.concatenate((np.eye(2)[None], axes), axis=0)
            links = choices[rng.integers(4, size=s.shape[1])]
            cols, steps = read_frame(links, s)
            tt = matrix_tensor(steps)
            exact = [signed_read(links, row) for row in s]
            close(steps, exact)
            gens = []
            for i in range(size):
                for x in axes:
                    gens.append(matrix_tensor([x if q == i else np.eye(2)
                                               for q in range(size)]))
            gens = np.array(gens)
            casimir = sum((x@x for x in gens))
            close(casimir, -3*size*np.eye(len(tt)))
            gram = sum(d @ d.T for d in cols)/m
            self.assertGreater(np.linalg.eigvalsh(gram).min(), .1)
            for i in range(size):
                q = slice(3*i, 3*i+3)
                close(gram[q, q], np.count_nonzero(s0[i])*np.eye(3))
            lifting = np.zeros_like(gens)
            for e, d in enumerate(cols):
                for a, x in enumerate(axes):
                    total = np.zeros_like(tt)
                    for i, row in enumerate(s):
                        tmp = exact.copy()
                        tmp[i] = read_derivative(links, row, e, x)
                        total += matrix_tensor(tmp)
                    close(total, np.einsum("i,iab->ab", d[:, a], gens) @ tt)
                    lifting += d[:, a, None, None]*total/m
            recovered = -np.einsum("iab,ij,jbc->ac", gens, np.linalg.inv(gram), lifting)
            close(recovered/(3*size), tt)
            self.assertGreater(np.linalg.norm(-np.einsum("iab,ibc->ac", gens, lifting)
                                              /(3*size)-tt), .01)

    def test_causal_score_integration(self):
        # Scalar compact charts. Smooth boundary factors ensure the score
        # identities hold exactly as polynomial integrals with triangular D.
        x = sp.symbols("u:3")
        prefix = [1, 1+x[0], 1+x[0]*x[1]]
        y = 2+x[0]*x[1]*x[2] + x[1]**2
        scores = []
        for j, v in enumerate(x):
            chi, p = 1-v*v, 3*(1-v*v)/4
            d = prefix[j]*(1+v)
            z = sp.cancel(sp.diff(p*chi*d, v)/p)
            a = 1 + sum(scores)
            self.assertEqual(sp.diff(a, v), 0)
            # No derivative on the earlier score is necessary.
            first = p*(a*z*y + a*chi*d*sp.diff(y, v))
            self.assertEqual(sp.integrate(first.expand(), (v, -1, 1)), 0)
            square = p*(z*z*y + chi*d*sp.diff(z*y, v))
            self.assertEqual(sp.integrate(square.expand(), (v, -1, 1)), 0)
            scores.append(z)
        self.assertNotEqual(sp.diff(scores[-1], x[0]), 0)
        rng = np.random.default_rng(44)
        for scale in (1.e-3, 1., 1.e3):
            x, z = rng.normal(size=(2, 1000, 12))*scale
            phi = lambda v: np.sqrt(1+(v*v).sum(axis=1))
            rhs = (x*z).sum(axis=1)/phi(x) + 3*(z*z).sum(axis=1)/phi(z)
            self.assertTrue(np.all(phi(x+z)-phi(x) <= rhs+1.e-14))


if __name__ == "__main__":
    unittest.main(verbosity=2)
