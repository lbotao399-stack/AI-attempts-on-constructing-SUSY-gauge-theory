"""Finite checks of the CE contraction, flux sectors and local ghost rows."""
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
from runpy import run_path
import unittest

import sympy as sp
from sympy.matrices.normalforms import smith_normal_form

HERE = Path(__file__).resolve().parent
LIB = run_path(str(HERE / "graded.py"))
Poly, variables, unit = [LIB[key] for key in ("Poly", "variables", "unit")]


def creations(dim):
    """Exterior multiplication with least-significant bit first."""
    out = []
    for i in range(dim):
        e = sp.zeros(1 << dim)
        bit = 1 << i
        for m in range(1 << dim):
            if not m & bit:
                e[m+bit, m] = (-1)**(m & (bit-1)).bit_count()
        out.append(e)
    return out


def cube_matrices(side):
    """Integer coboundary on vertices, links and faces of the periodic cell complex."""
    points = list(product(range(side), repeat=4))
    index = {p: i for i, p in enumerate(points)}
    planes = list(combinations(range(4), 2))
    n = len(points)
    d0, d1 = sp.zeros(4*n, n), sp.zeros(6*n, 4*n)

    def shift(x, k):
        p = list(x)
        p[k] = (p[k]+1) % side
        return index[tuple(p)]

    for i, x in enumerate(points):
        for k in range(4):
            d0[4*i+k, i], d0[4*i+k, shift(x, k)] = -1, 1
        for plane, (k, l) in enumerate(planes):
            j = 6*i+plane
            d1[j, 4*i+k], d1[j, 4*shift(x, k)+l] = 1, 1
            d1[j, 4*shift(x, l)+k], d1[j, 4*i+l] = -1, -1
    return d0, d1


class Resolution(unittest.TestCase):
    def test_casimir_laplacian(self):
        # One SU(2), pullback action on the direct sum 1 + ad.
        tens = sp.kronecker_product
        eps = creations(3)
        z = sp.zeros(32)
        x, b, d = [], [], z
        for i in range(3):
            j, k = (i+1) % 3, (i+2) % 3
            t = sp.zeros(4)
            t[j, k], t[k, j] = 1, -1
            x.append(tens(sp.eye(8), t))
            b.append(tens(eps[j]*eps[k].T-eps[k]*eps[j].T, sp.eye(4)))
            d += tens(eps[i], sp.eye(4))*(x[i]+b[i]/2)
        self.assertEqual(d*d, z)
        casimir = -sum((p*p+(p+q)*(p+q) for p, q in zip(x, b)), z)/2
        self.assertEqual(d*d.T+d.T*d, casimir)
        proj = sp.zeros(32)
        for i in (0, 7):
            proj[4*i+3, 4*i+3] = 1
        self.assertEqual(casimir.rank(), 30)
        self.assertEqual(proj*casimir, z)
        k = d.T*(casimir+proj).inv()
        self.assertEqual(k*k, z)
        self.assertEqual(k*d+d*k, sp.eye(32)-proj)
        self.assertGreaterEqual(min(m for m in casimir.eigenvals() if m), 1)
        self.assertGreaterEqual(min((sp.eye(32)-k.T*k).eigenvals()), 0)

    def test_abelian_components(self):
        d0, d1 = cube_matrices(2)
        self.assertFalse(any(d1*d0))
        # Torsion here would give an incorrect count of components of the kernel.
        diagonal = smith_normal_form(d1, domain=sp.ZZ).diagonal()
        self.assertTrue(all(abs(d) <= 1 for d in diagonal))
        nullity = d1.cols - sum(1 for d in diagonal if d)
        self.assertEqual(nullity, 16+3)
        self.assertEqual(nullity-d0.rank(), 4)
        # Diagonal U(1) cap. A flux n fits iff 1-cos(pi*n/N^2)<240^-2
        # on the principal sheet. Enclose the small angles with rational bounds.
        def check_flux(n, side, fits):
            a, b = F(314*n, 100*side**2), F(315*n, 100*side**2)
            self.assertLess(b, 1)
            if fits:
                self.assertLess(b*b/2, F(1, 240**2))
            else:
                self.assertGreater(a*a/2-b**4/24, F(1, 240**2))

        check_flux(1, 16, False)
        check_flux(1, 32, True)
        check_flux(2, 32, False)
        self.assertEqual((2*1+1)**6, 729)

    def test_profile_defect_and_rigid_module(self):
        # Two odd coordinates, two local translations, two commuting ghosts.
        # A skew shift between sites gives a nontrivial quadratic bracket.
        (l, r, t, u), (p, q, z, w, ts, us) = variables(4, 6)
        one = unit(6)
        dt, du = 2*z*z, 2*w*w
        m, n = 4*z*z, 4*w*w
        row_l, row_r = z+t*r, w-u*l
        h_tau = -ts*dt-us*du
        j = -p*row_l-q*row_r+(p*p*m+q*q*n)*F(1, 2)
        h = j+h_tau
        mix = -p*q*(t*n-u*m)
        self.assertTrue(mix)

        def delta(f):
            return -(f.even(0).odd(0)+f.even(1).odd(1)
                     +f.even(4).odd(2)+f.even(5).odd(3))

        def linear(f):
            return row_l*f.odd(0)+row_r*f.odd(1)+dt*f.odd(2)+du*f.odd(3)

        def jet(f, order):
            return Poly(((mask, v), a) for (mask, v), a in f.items()
                        if v[2]+v[3]+(mask >> 2).bit_count() <= order)

        self.assertFalse(delta(h))
        self.assertEqual(F(1, 2)*delta(h*h),
                         -p*linear(row_l)-q*linear(row_r)+mix)
        eh, ej = h.exp(6, 5), j.exp(6, 5)
        ih, ij = (-h).exp(6, 4), (-j).exp(6, 4)
        for f in (one, one+l*r, p*l*t+q*r*u, p*q+u*r):
            a = jet(ih*jet(delta(eh*f), 4), 4)
            inner = ej*f
            b = jet(ij*jet(delta(inner)+dt*inner.odd(2)+du*inner.odd(3), 4), 4)
            self.assertEqual(a, b)
            if f == one+l*r:
                direct = (linear(f)-p*f*linear(row_l)-q*f*linear(row_r)
                          -p*m*f.odd(0)-q*n*f.odd(1)+mix*f)
                self.assertEqual(a, direct)


if __name__ == "__main__":
    unittest.main()
