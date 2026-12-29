"""Independent finite checks of chiral currents and the flavor BV lift."""
from fractions import Fraction as F

from pathlib import Path
from runpy import run_path
import unittest

import sympy as sp

here = Path(__file__).resolve().parent
alg = run_path(str(here / "graded.py"))
Poly, variables = alg["Poly"], alg["variables"]
gam, chir, c = run_path(str(here.parent / "check_ward_mass_response.py"))["donor_spin"]()


def add(items):
    return sum(items, Poly())


def contract(row, col):
    return add(x*y for x, y in zip(row, col, strict=True))


def kron(*mats):
    return sp.kronecker_product(*mats)


def gw_twosite():
    # D in site-spin order, real, gapped and exactly GW, with a nontrivial
    # spin derivative and charge-conjugation transpose.
    skew = sp.Matrix([[0, 1], [-1, 0]])
    d = (sp.eye(8)+2*kron(skew, gam[3]))/5
    g = kron(sp.eye(2), chir)
    cc = kron(sp.eye(2), c)
    return d, g, cc


class Flavor(unittest.TestCase):
    def test_local_current_and_matrix_identities(self):
        # Work at both spectral endpoints and in the interior, left and right.
        base, gr, cr = gw_twosite()
        a = sp.diag(2, -1)
        v = sp.Matrix([[0, 1], [-1, 0]])
        alpha = sp.diag(3, 3, 3, 3, -2, -2, -2, -2)
        for d0 in [base, (sp.eye(8)-gr)/2, sp.zeros(8), sp.eye(8)]:
            d, g, cc, p = [kron(sp.eye(2), m) for m in [d0, gr, cr, alpha]]
            n = len(d0[:, 0])*2
            ident, zero = sp.eye(n), sp.zeros(n)
            self.assertEqual(d.T*cc, cc*d)
            self.assertEqual(d.H, g*d*g)
            self.assertEqual(g*d+d*g, 2*d*g*d)
            aa, vv = kron(a, sp.eye(8)), kron(v, sp.eye(8))
            j = sp.Matrix.vstack(ident, -ident)
            t = sp.Matrix([[g*(ident-d), g], [g*d, zero]])
            self.assertEqual(t*j, -j*g*d)
            self.assertEqual((sp.eye(2*n)-t*t), -j*(ident-d.H)*sp.Matrix.hstack(d, ident))
            kinetic = sp.diag(cc*d, -cc)
            self.assertEqual(t.T*kinetic+kinetic*t, sp.zeros(2*n))
            m = sp.diag(p*vv, p*vv)+sp.diag(p*aa, p*aa)*t
            current = cc*((d*p*vv-p*vv*d)+(ident-2*d)*g*(p*aa*d-d*p*aa))
            self.assertEqual(kinetic*m+m.T*kinetic, sp.diag(current, zero))
            self.assertEqual(m.trace(), (aa*p*g*(ident-d)).trace())
            kernel = (ident-d.H)*cc.inv()
            self.assertEqual(kernel, -kernel.T)
            self.assertEqual(g*d*kernel+kernel*(g*d).T, zero)
            self.assertEqual((j*vv*kernel*j.T).T, j*vv*kernel*j.T)
            # An arbitrary extra skew form in L=eta+X, including a singular one.
            l = sp.Matrix.hstack(ident, ident)
            skew = vv*aa-(vv*aa).T
            self.assertEqual(j.T*(kinetic+l.T*skew*l), cc*sp.Matrix.hstack(d, ident))

    def test_r_ghost_and_unsummed_link(self):
        d, g, cc = gw_twosite()
        for mu in gam:
            row = cc*kron(sp.eye(2), mu)
            eta = g.T*row+row*g*(sp.eye(8)-d)
            x = row*g
            self.assertEqual(eta, -x*d)
            self.assertNotEqual(eta, x*d)
            self.assertEqual(g.T*row+row*g, sp.zeros(8))
            self.assertNotEqual(-g.T*row+row*g, sp.zeros(8))

    def test_exact_quantum_equation_for_three_flavor_ghosts(self):
        # Complexify su(2). At one chirality use the basis
        # V = [[0,1],[-1,0]], A = [[0,1],[1,0]], B = diag(1,-1).
        # Two spin components in that chirality with C = V.
        # Every field and ghost is odd, every antifield is even.
        n = 11
        x, theta = variables(n, n)
        v, a, b = x[8:]
        def axial(q):
            return [b*q[0]+a*q[2], b*q[1]+a*q[3],
                    a*q[0]-b*q[2], a*q[1]-b*q[3]]
        def vector(q):
            return [v*q[2], v*q[3], -v*q[0], -v*q[1]]
        def delta(f):
            return -add(f.even(i).odd(i) for i in range(n))
        def bracket_even(f, h):
            return delta(f*h)-delta(f)*h-f*delta(h)
        # c=vV+aA+bB. c^2 = (-2ab)V+(-2vb)A+(2va)B.
        ce = [-2*a*b, -2*v*b, 2*v*a]
        principal, aux = x[:4], x[4:8]
        total = [u+y for u, y in zip(principal, aux)]
        difference = [u-y for u, y in zip(theta[:4], theta[4:8])]
        # a_matrix^2=(-2ab)V. V tensor C^-1=-V tensor V.
        for d in (0, 1):
            primary_shift = axial([(1-d)*u+y for u, y in zip(principal, aux)])
            aux_shift = axial([d*u for u in principal])
            rows = [u+y for u, y in zip(primary_shift+aux_shift, vector(principal)+vector(aux))]
            h1 = -contract(theta, rows+ce)
            h2 = 2*(1-d)*a*b*(difference[0]*difference[3]-difference[1]*difference[2])
            ferm = d*(x[0]*x[1]+x[2]*x[3])-(x[4]*x[5]+x[6]*x[7])
            # An independent interaction depending on all four summed slots.
            interaction = F(3, 11)*total[0]*total[1]*total[2]*total[3]
            action = ferm+interaction
            self.assertFalse(delta(h1+h2))
            self.assertFalse(bracket_even(action, h1))
            self.assertEqual(bool(bracket_even(h1, h1)), d == 0)
            self.assertFalse(bracket_even(h1, h1)+2*bracket_even(action, h2))
            self.assertFalse(bracket_even(h1, h2))
            self.assertFalse(bracket_even(h2, h2))
            self.assertFalse(delta(action+h1+h2))
            # Direct QME on the entire exponential, not on its logarithm.
            self.assertFalse(delta((action+h1+h2).exp(n, 5)))
            if d == 0:
                self.assertTrue(delta((action+h1-h2).exp(n, 5)))


if __name__ == "__main__":
    unittest.main(verbosity=2)
