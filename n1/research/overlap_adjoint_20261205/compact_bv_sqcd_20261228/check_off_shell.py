"""The weighted auxiliary shift at all skew ranks and off-shell momentum identities."""
from fractions import Fraction as F
from math import prod
from pathlib import Path
from runpy import run_path
import os
import unittest

os.environ["OPENBLAS_NUM_THREADS"] = "1"
import numpy as np
import sympy as sp

here = Path(__file__).resolve().parent
a = run_path(str(here/"higgs.py"))
graded = run_path(str(here/"graded.py"))
Poly = graded["Poly"]


def charge_columns(r, z):
    d, n = r.d, r.n
    t = np.zeros((r.nf, d+2*n), complex)
    g = np.zeros((d+2*n, d+2*n))
    t[:4*d, :d] = np.kron(np.eye(d), (a["chir"]@z)[:, None])
    g[:d, :d] = np.eye(d)
    for j, s in enumerate(a["signs"]):
        left = slice(d+j*n, d+(j+1)*n)
        right = slice(d+(1-j)*n, d+(2-j)*n)
        t[4*d:, left] = np.kron(np.eye(n), 1j*a["b"][s]*(a["proj"][s]@z)[:, None])
        g[left, right] = np.eye(n)
    return t, g


def close(x, y):
    np.testing.assert_allclose(x, y, rtol=1.e-10, atol=1.e-10)


def projection(poly):
    """Top eta coefficient, preserving all remaining odd variables."""
    return {i: value for (i, _), value in poly.items() if i & 15 == 15}


def combine(columns):
    return sum(columns, Poly())


def dot(x, y):
    return combine(a*b for a, b in zip(x, y, strict=True))


class OffShell(unittest.TestCase):
    def test_auxiliary_slots(self):
        p = np.array([.23, -.45, .61, -.76])
        zlist = list(a["unit"])+[a["unit"][i]+a["unit"][j] for i, j in a["planes"]]
        zlist.append(np.array([.4, -.7j, .1+.53j, -.6+.33j]))
        for colors, f in [(1, 2), (2, 3), (3, 5)]:
            r = a["Vacuum"](*a["dflat"](colors, f))
            k = r.spin(p)
            for z in zlist:
                t, g = charge_columns(r, z)
                u, v, h = r.susy(p, z)
                trans = 1j*z@a["c"]@a["slash"](p)@z
                close(t@g@t.T, h)
                close(u@t, 0.)
                qb = g@t.T@k
                close(qb@v, 0.)
                close(qb@t, -trans*np.eye(g.shape[0]))
                close(v@u+t@qb, -trans*np.eye(r.nf))
                # Check both orders of the white / spin contraction.
                close(qb@(-np.linalg.inv(k)), -g@t.T)
                close(-np.linalg.inv(k)@r.spin(-p).T@t@g, t@g)
                # The two extra profile terms cancel for independent momenta.
                close(t.T@k, g@qb)

    def test_all_skew_ranks(self):
        # Principal odd variables followed by one spin partner and three odd b*.
        odd, _ = graded["variables"](8, 0)
        eta, partner = odd[:4], odd[4]
        r = [odd[5]+2*odd[6], -odd[7]+odd[5], 3*odd[7]-odd[6], odd[5]+odd[7]]
        for rank in (0, 2, 4):
            spin = dot(eta, [partner, 2*partner, -partner, 4*partner])
            if rank >= 2:
                spin += (eta[0]+eta[2])*(eta[1]-3*eta[3])
            if rank == 4:
                spin += 4*eta[2]*eta[3]
            e = [spin.odd(i) for i in range(4)]
            k = [[e[i].odd(j).get((0, ()), 0) for j in range(4)] for i in range(4)]
            self.assertEqual(sp.Matrix(k).rank(), rank)
            kr = [combine(k[i][j]*r[j] for j in range(4)) for i in range(4)]
            left = (spin+dot(r, e)).exp(0, 8)
            right = (spin-F(1, 2)*dot(r, kr)).exp(0, 8)
            for mask in range(16):
                subset = [i for i in range(4) if (mask >> i) & 1]
                l = prod((eta[i] for i in subset), start=left)
                y = prod((eta[i]-r[i] for i in subset), start=right)
                self.assertEqual(projection(l), projection(y))
            if rank < 4:
                self.assertEqual(projection(spin.exp(0, 4)).get(15, 0), 0)
            self.assertTrue(projection(prod(eta, start=left)))

    def test_gaussian_shift(self):
        # Formal real and conjugate complex auxiliary covariance, through degree six.
        s, x, y = sp.symbols("s x y")
        b, u, w = sp.symbols("b u w")

        def moment(j, k, l):
            if j % 2 or k != l:
                return 0
            return sp.factorial2(j-1)*sp.factorial(k)

        def average(poly):
            return sum(coef*moment(*degrees)
                       for degrees, coef in sp.Poly(poly, b, u, w).terms())

        for obs in (sp.Integer(1), b*u, w*b**2, u*w, b**2*u*w):
            q = b*s+u*x+w*y
            lhs = average(sum(q**j/sp.factorial(j) for j in range(7))*obs)
            exp = s*s/2+x*y
            rhs = average(obs.subs({b: b+s, u: u+y, w: w+x}))
            rhs *= sum(exp**j/sp.factorial(j) for j in range(4))
            self.assertTrue(all(sum(deg) > 6 or v == 0
                                for deg, v in sp.Poly(lhs-rhs, s, x, y).terms()))


if __name__ == "__main__":
    unittest.main()
