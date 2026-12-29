"""Exact flux and algebra checks in the color convention of simple_flux.md."""
from itertools import combinations, product
from pathlib import Path
from runpy import run_path
import unittest
import sympy as sp

ov = run_path(str(Path(__file__).with_name("overlap.py")))
gamma = tuple(sp.Matrix(g).applyfunc(sp.nsimplify) for g in ov["GAMMA"])
ci = sp.Matrix(ov["C"]).applyfunc(sp.nsimplify).inv()
pairs = tuple(combinations(range(4), 2))
g2 = [gamma[i]*gamma[j] for i, j in pairs]
eye = sp.eye(4)
t = [g*ci for g in gamma]


def slash(v):
    return sum((v[i]*gamma[i] for i in range(4)), sp.zeros(4))


def comm(a, b):
    return a*b-b*a


def design():
    """Unnormalized D4 roots, divided by sqrt(2) in the moments."""
    for i, j in pairs:
        for a, b in product((-1, 1), repeat=2):
            yield eye[:, i]*a+eye[:, j]*b


def surfaces():
    # Areas and propagators are divided by pi^2 and multiplied by pi^2.
    # E(n n) is sum(u u)/(2*24), E(n^4) is sum(u^4)/(4*24).
    normals = list(design())
    spin = sum((slash(u)*slash(u) for u in normals), sp.zeros(4))*ci/24
    curv = [sp.zeros(4, 16) for _ in pairs]
    for u in normals:
        m = slash(u)
        for k, (i, j) in enumerate(pairs):
            h = 2*comm(gamma[i], gamma[j])-2*(u[i]*comm(m, gamma[j])
                                                -u[j]*comm(m, gamma[i]))
            # -2*pi^2 * kappa' and the two extra factors of the normal
            line = -h*m/96
            curv[k] += sp.Matrix.hstack(*(u[a]*line for a in range(4)))
    return spin.applyfunc(sp.expand), [a.applyfunc(sp.expand) for a in curv]


def charges(p, spin, curv):
    qs = [sp.zeros(10) for _ in range(4)]
    jet = sp.Matrix.vstack(*(a*eye for a in p))
    for k in range(6):
        qx, qf = g2[k]*spin, curv[k]*jet
        for a, q in enumerate(qs):
            q[:4, 4+k] = qx[a, :].T
            q[4+k, :4] = qf[a, :]
    return qs


def mass_shell(p):
    """Solutions of the linear Dirac, Maxwell and Bianchi equations."""
    x = sp.Matrix.hstack(*slash(p).nullspace())
    transverse = sp.Matrix.hstack(*p.T.nullspace())
    curls = sp.Matrix.vstack(*(p[i]*transverse[j, :]-p[j]*transverse[i, :]
                               for i, j in pairs))
    f = sp.Matrix.hstack(*curls.columnspace())
    return sp.diag(x, f)


class SimpleFlux(unittest.TestCase):
    def test_spherical_design(self):
        u = list(design())
        self.assertEqual(len(u), 24)
        for i, j, k, l in product(range(4), repeat=4):
            want = 4*((i == j and k == l)+(i == k and j == l)+(i == l and j == k))
            self.assertEqual(sum(x[i]*x[j]*x[k]*x[l] for x in u), want)

    def test_flux_on_letters(self):
        spin, curv = surfaces()
        self.assertEqual(spin, 2*ci)
        eq = sp.Matrix.hstack(*gamma)
        on = sp.Matrix.hstack(*eq.nullspace())
        for (i, j), a in zip(pairs, curv):
            want = sp.zeros(4, 16)
            want[:, 4*i:4*i+4] = -gamma[j]
            want[:, 4*j:4*j+4] = gamma[i]
            self.assertEqual((a-want)*on, sp.zeros(4, 12))
        pts = [eye[:, i]+sp.I*eye[:, j] for i, j in pairs]
        pts += [sp.Matrix([1, 2, 2, 3*sp.I]), sp.Matrix([5*sp.I, 4, 0, 3])]
        for p in pts:
            self.assertEqual(p.dot(p), 0)
            u = mass_shell(p)
            self.assertEqual(u.shape, (10, 4))
            qs = charges(p, spin, curv)
            for a, q in enumerate(qs):
                self.assertEqual(sp.Matrix.hstack(u, q*u).rank(), 4)
                for b, qb in enumerate(qs):
                    c = 4*sum(p[i]*t[i][a, b] for i in range(4))
                    self.assertEqual(((q*qb+qb*q)*u-c*u).applyfunc(sp.expand),
                                     sp.zeros(10, 4))
        print("Sphere design with 24 roots and", 16*len(pts),
              "on-shell brackets at translation coefficient 4")

    def test_charge_and_cost(self):
        for h in range(2, 101):
            m = 2*h
            self.assertEqual((2-(-2)) % m == 0, h == 2)
            self.assertEqual(3 % m in {1, m-1}, h == 2)
            self.assertNotIn(2, {0, m})
        loss = sp.Rational(1, 100)
        for w2 in range(6, 201):
            w = sp.Rational(w2, 2)
            for low, shift in ((sp.Rational(7, 2), sp.Rational(1, 2)), (3, 1)):
                self.assertGreaterEqual(low+w-2*loss, w+shift+1-2*loss)
                e = 4+shift+loss+w-4+loss-(w+shift+1-5*loss)
                self.assertLess(e, -sp.Rational(9, 10))
        self.assertLess(4+2*loss-(5-3*loss), -sp.Rational(9, 10))


if __name__ == "__main__":
    unittest.main()
