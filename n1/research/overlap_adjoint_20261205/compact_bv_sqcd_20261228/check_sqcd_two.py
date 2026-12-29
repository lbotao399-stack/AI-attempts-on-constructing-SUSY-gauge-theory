"""Charged test for sqcd_two.md on index-matched synthetic GW blocks."""
from math import factorial
from pathlib import Path
from runpy import run_path
from unittest import TestCase, main

import numpy as np
from scipy.linalg import block_diag
import sympy as sp

bp = run_path(str(Path(__file__).with_name("check_sqcd_pole.py")))
op, close = bp["op"], bp["close"]
dg, dw, h, br = bp["make_blocks"]()
idx = np.arange(8*5).reshape(8, 5)[:, :4].ravel()
df = br[np.ix_(idx, idx)]
wg = op["realify"](op["su_generators"](2))
w = np.array([[.42+.2j, .37-.2j, .57, -.21j], [-.34j, .71, .32j, .18+.07j]])
WF = np.array([block_diag(T, T) for T in bp["W"]])
DG = bp["killing"](8)
DW = bp["killing"](12)
DD = bp["glue"](12, [(range(6), dw), (range(6, 12), dw)])


def first(A, n):
    # Extract the linear coefficient of exp(sum S_+) in an eight-point DFT.
    # There are at most 2*n independent site-color factors.
    z = np.exp(2j*np.pi*np.arange(2*n+1)/(2*n+1))
    pf = np.array([bp["integrate"](bp["with_source"](A.copy(), n, q)) for q in z])
    return np.mean(pf/z)


def reference(q):
    A = op["sqcd_matrix"](h, df, w, wg, 1., summed=True)
    response = first(A, 3)
    p = bp["integrate"](np.kron(np.eye(2), bp["C"])@bp["Dfree"])
    s = np.linalg.svd(np.eye(len(br))-br, compute_uv=False)
    T = np.prod(s[:-2])
    d = (q/2)**4*q/np.sqrt(3)
    return d**8*p**3*(2/(q*q/2))*T*response


def large(q, eps, varying):
    phi = np.zeros((2, 12), complex)
    phi[:, 0] = q/eps
    phi[:, [7, 8, 10, 11]] = w
    gg, ff = dg, DD
    if varying:
        phi[1, 0] += .13+.21j
        phi[1, 6] = .17+.23j
        phi[:, 1:6] += 1j*eps*np.array([.1, -.23, .79, -.4, .11])
        gg = bp["perturb"](dg, DG, eps)
        ff = bp["perturb"](DD, DW, eps)
    A = op["sqcd_matrix"](gg, ff, phi, WF, 1., summed=True)
    r = np.ones(len(A))
    r[64:128].reshape(8, 8)[:, :5] = eps
    return first(r[:, None]*A*r, 8)/eps**2


class TwoColor(TestCase):
    def test_residual(self):
        close(bp["index"](DD), 4.)
        close(bp["index"](df), 2.)
        close(bp["index"](h), 4.)
        q = 2.2
        target = reference(q)
        self.assertGreater(abs(target), 1.e-15)
        for flag in [False, True]:
            errs = [abs(large(q, eps, flag)/target-1.)
                    for eps in [.02, .004, .0008, .00016]]
            for a, b in zip(errs, errs[1:]):
                self.assertLess(b, .5*a)
            self.assertLess(errs[-1], .001)

    def test_volume(self):
        for r in range(1, 5):
            for b in range(4):
                vol = sp.prod(sp.Rational(factorial(i), factorial(i+b)) for i in range(r))
                # Andreief with the squared Vandermonde and weight x^(2b) exp(-x).
                moment = lambda k: sp.det(sp.Matrix(r, r, lambda i, j: sp.factorial(i+j+k)))
                ratio = vol**2*moment(2*b)/moment(0)
                result = sp.prod(sp.Rational(factorial(i)*factorial(i+2*b),
                                              factorial(i+b)**2) for i in range(r))
                self.assertEqual(ratio, result)

    def test_neutral(self):
        rng = np.random.default_rng(202)
        make = lambda n, m: rng.normal(size=(n, m))+1j*rng.normal(size=(n, m))
        for r, b in [(1, 1), (2, 2), (2, 3), (3, 4)]:
            S = np.diag(np.arange(1, r+1))
            x = [(make(r, b), make(b, r), make(2, b), make(b, 2)) for _ in range(4)]
            def angular(z, c):
                d = sum(a*np.block([[S@S, z*S@B], [z*A@S, z*z*A@B+P@Q]])
                        for a, (B, A, Q, P) in zip(c, x))
                return np.linalg.det(d)
            c1, c2 = [.1, .3, -.2, .4], [.15, .08, .5, .07]
            average = np.mean([angular(z, c1)*angular(z, c2) for z in
                               np.exp(2j*np.pi*np.arange(4*b+1)/(4*b+1))])
            def exact(c):
                light = sum(a*(P@Q) for a, (_, _, Q, P) in zip(c, x))
                return sum(c)**r*np.linalg.det(S)**2*np.linalg.det(light)
            close(average, exact(c1)*exact(c2), 1.e-8)


if __name__ == "__main__":
    main()
