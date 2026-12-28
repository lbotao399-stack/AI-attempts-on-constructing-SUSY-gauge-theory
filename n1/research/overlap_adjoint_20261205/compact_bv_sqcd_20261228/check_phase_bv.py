"""Checks for phase_bv.md and phase_continuum.md in both frames."""
from fractions import Fraction as F
from pathlib import Path
from runpy import run_path
from unittest import TestCase, main

import numpy as np
from scipy.linalg import block_diag
import sympy as sp

here = Path(__file__).parent
bp = run_path(str(here/"check_sqcd_pole.py"))
d = run_path(str(here/"check_summed_density.py"))
op, close = bp["op"], bp["close"]
mv, dot, pi, variables = [d[k] for k in ("mv", "dot", "pi", "variables")]


def rot(t, sign=1):
    return np.diag(np.exp(1j*sign*t*np.diag(op["CHI"])))


class Phase(TestCase):
    def test_rotation(self):
        for t in [.37, -.29, 1.7]:
            P, M = rot(t), rot(t, -1)
            close(P@M, np.eye(4))
            close(np.linalg.det(P), 1.)
            for gamma in op["GAMMA"]:
                close(P.T@op["C"]@gamma@P, op["C"]@gamma)
                close(M@gamma, gamma@P)
            close(P.T@op["C"]@M, op["C"])
            z = np.array([1., .3j, -.2j, .8])
            def sym(u):
                v = op["CHI"]@u
                return [4*np.outer(v, v), -4*(np.outer(u, u)-np.outer(v, v))]
            m0, m1 = sym(z)
            n0, n1 = sym(P@z)
            close(P@m0@P.T, n0)
            close(M@m1@M.T, n1)
            # Nonzero-index example with D=0 plus and D=1 minus.
            D = (d["I"]-d["G"])//2
            B = d["pi"](d["action"](D, d["eta"], d["L"]).exp(0, 4))
            self.assertTrue(B)
            for (mask, _), _value in B.items():
                ids = [i for i in range(4) if (16 << i) & mask]
                close(np.exp(2j*t)*np.prod(np.diag(P)[ids]), 1.)
            # Joint base Jacobian including the commuting ghost.
            close(np.linalg.det(P)/np.linalg.det(block_diag(P, M)), 1.)

    def test_split_shift(self):
        # A real B=3/5 models a non-real unit normal with U^T U=3/5.
        D, C = d["Ds"][0], d["C"]
        Dm = sp.Matrix(D)
        G = (Dm.inv()-sp.eye(4)) * (-sp.Matrix(C))
        F1 = -(Dm-Dm.T)/2
        B = sp.Rational(3, 5)
        R = (-B*sp.eye(4)+F1*(1-B**2))*(-sp.Matrix(C))
        T = B*sp.Matrix(C)
        self.assertEqual(R.T, -R)
        M = sp.Matrix.vstack(sp.Matrix.hstack(G, T), sp.Matrix.hstack(T, R))
        self.assertEqual(M.T, -M)
        ell = variables(12, 0)[0][:4]
        a, k = variables(12, 0)[0][4:8], variables(12, 0)[0][8:]
        Ginv, H, R = [np.array(A.tolist(), dtype=object) for A in (G.inv(), T, R)]
        shifted = [x-y for x, y in zip(ell, mv(H, k))]
        scalar = F(1, 2)*dot(k, mv(R, k))
        exponent = dot(a, ell)+scalar+F(1, 2)*dot(shifted, mv(Ginv, shifted))
        norm = pi((F(1, 2)*dot(ell, mv(Ginv, ell))).exp(0, 2))
        joint = F(1, 2)*dot(a+k, mv(np.array(M.tolist(), dtype=object), a+k))
        self.assertFalse(pi(exponent.exp(0, 6))-norm*joint.exp(0, 4))

    def test_branch_and_operations(self):
        # Numeric output, two opposite odd operations, and derivative labels.
        for d0 in [2, 3, 7]:
            n = 2*d0
            a = .37
            beta = 2*np.pi/n
            close(rot(a-beta)@rot(beta), rot(a))
            close(np.exp(1j*n*(a-beta)), np.exp(1j*n*a))
            self.assertGreater(abs(np.exp(-1j*beta)-1), .1)
            for charge in [-1, 1]:
                inputs = np.array([2, -5, 3])
                for out in [charge, charge+n, charge-2*n]:
                    action = lambda t: np.exp(1j*t*(charge+sum(inputs)-out))
                    close(action(a), action(a+beta))
                # Two nested operations with a charged intermediate output.
                for mid in [charge+2, charge+2+n]:
                    factor = np.exp(1j*a*(charge+2-mid))
                    factor *= np.exp(1j*a*(-charge+mid-2-n))
                    close(factor, np.exp(-1j*a*n))


if __name__ == "__main__":
    main()
