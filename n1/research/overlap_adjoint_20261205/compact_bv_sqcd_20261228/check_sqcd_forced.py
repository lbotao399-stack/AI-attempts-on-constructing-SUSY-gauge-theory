"""Numerical and exact tests for paying for all forced matter directions."""
from pathlib import Path
from runpy import run_path
from unittest import TestCase, main

import numpy as np
from scipy.linalg import expm
import sympy as sp

op = run_path(str(Path(__file__).with_name("overlap.py")))
rng = np.random.default_rng(36792)


def unit(n):
    x = rng.normal(size=(n, n))+1j*rng.normal(size=(n, n))
    return expm(x-x.conj().T)


def close(x, y=0., tol=3.e-8):
    np.testing.assert_allclose(x, y, atol=tol, rtol=tol)


def left(form, idx):
    out = {}
    for key, v in form.items():
        if idx in key:
            pos = key.index(idx)
            out[key[:pos]+key[pos+1:]] = (-1)**pos*v
    return out


def mul(*args):
    ans = {(): 1}
    for form in args:
        new = {}
        for a, x in ans.items():
            for b, y in form.items():
                if not set(a).isdisjoint(b):
                    continue
                k = tuple(sorted(a+b))
                new[k] = new.get(k, 0)+(-1)**sum(i>j for i in a for j in b)*x*y
        ans = new
    return ans


def add(*forms):
    ans = {}
    for term, form in forms:
        for k, v in form.items():
            ans[k] = ans.get(k, 0)+term*v
    return ans


class Forced(TestCase):
    def test_singular_directions(self):
        for n in range(3, 9):
            for f in range(1, n):
                # D-flat with hierarchies, a zero singular value allowed.
                axis = unit(n)
                for spectrum in [np.geomspace(1.e-4, 1.e5, f),
                                 (np.arange(f)+.5)*np.arange(f)]:
                    Q = (axis[:, :f]*spectrum)@unit(f)
                    P = (axis[:, :f]*spectrum)@unit(f)
                    # Complement mode has at most bounded overlap with each
                    # root column. Include a difficult highly unequal example.
                    w = axis[:, -1]+(axis[:, :f]@(1/(1+spectrum)))
                    w /= np.linalg.norm(w)
                    self.assertLess(np.linalg.norm(P.conj().T@w), np.sqrt(f)+.01)
                    R = axis[:, f:]@axis[:, f:].conj().T/(n-f)
                    close(R@Q)
                    close(P.conj().T@R)
                    for Y, Z in [(Q, P), (P, Q)]:
                        u, s, v = np.linalg.svd(Y, full_matrices=False)
                        for i in range(f):
                            X = np.outer(w, u[:, i].conj())
                            X -= np.trace(X)*R
                            close(np.trace(X))
                            close(X@Y, s[i]*np.outer(w, v[i]))
                            self.assertLess(np.linalg.norm(Z.conj().T@X), np.sqrt(f)+.1)
                            # Taking -X^dagger interchanges the two orbit rows.
                            close(Y.conj().T@X.conj().T, s[i]*np.outer(v[i].conj(), w.conj()))
                    bound = np.prod(1+np.linalg.svd(P, compute_uv=False))
                    bound *= np.prod(1+np.linalg.svd(Q, compute_uv=False))
                    self.assertLessEqual(abs(np.linalg.det(P.conj().T@Q)), bound*1.00001)

    def test_moment_mismatch(self):
        for n in [4, 6, 9]:
            f = n-2
            axis = unit(n)
            Q = (axis[:, :f]*np.arange(1, f+1))@unit(f)
            P = Q@unit(f)+.003*unit(n)[:, :f]
            R = axis[:, f:]@axis[:, f:].conj().T/(n-f)
            D = Q@Q.conj().T-P@P.conj().T
            traceless = D-np.eye(n)*np.trace(D)/n
            self.assertLess(np.linalg.norm(P.conj().T@R)**2,
                            2*np.linalg.norm(traceless))
            self.assertLessEqual(np.linalg.norm(D, 2), 2*np.linalg.norm(traceless, 2))

    def test_intertwiner_on_real_links(self):
        V, shape = 16, (2,)*4
        x = rng.normal(size=(V, 4, 3, 3))*.0001
        links = expm(x-x.swapaxes(-1, -2))
        D = op["overlap"](links, shape)[0]
        D0 = op["overlap"](np.ones((V, 4, 1, 1)), shape)[0]
        for s in [1., 7., 156.]:
            q = s*np.array([.34, .53, .91])
            iq = np.kron(np.eye(4*V), q[:, None])
            err = D@iq-iq@D0
            self.assertLess(np.linalg.norm(err), 20*np.linalg.norm(links@q-q))

    def test_two_simultaneous_derivatives(self):
        # Variables are gluinos 0,1, matter 2,3 and four more original slots.
        # Distinct forced forms use only the two matter slots.
        a, b = sp.symbols("a b")
        x = [{(i,): 1} for i in range(8)]
        S = {(0, 2): a, (1, 3): b, (0, 1): 3, (0, 4): 1,
             (1, 5): 2, (2, 6): -4, (3, 7): 5,
             (4, 6): 7, (5, 7): 1, (6, 7): 11}
        ex = add(*[(1/sp.factorial(j), mul(*([S]*j))) for j in range(5)])
        def integral(P):
            return sp.expand(mul(P, ex).get(tuple(range(8)), 0))
        e = [add((a, x[2]), (-1, left(S, 0))),
             add((b, x[3]), (-1, left(S, 1)))]
        self.assertTrue(all(a not in sp.sympify(v).free_symbols and
                            b not in sp.sympify(v).free_symbols
                            for r in e for v in r.values()))
        # Remove a*x2 then b*x3. Preserve the deletion of the first error.
        for f in [{(): 1}, mul(x[0], x[6]), mul(x[1], x[4]), mul(x[0], x[1])]:
            def substitute(P, i):
                return add((1, mul(e[i], P)), (-1, left(P, i)))
            lhs = a*b*integral(mul(x[2], x[3], f))
            rhs = -integral(substitute(substitute(f, 0), 1))
            self.assertEqual(sp.expand(lhs-rhs), 0)


if __name__ == "__main__":
    main()
