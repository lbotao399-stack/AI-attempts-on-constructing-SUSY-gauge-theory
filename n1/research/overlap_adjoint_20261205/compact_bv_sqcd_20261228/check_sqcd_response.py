"""Algebra of the positive response in sqcd_response.md."""
from math import factorial
from pathlib import Path
from runpy import run_path
from unittest import TestCase, main

import numpy as np
import sympy as sp

two = run_path(str(Path(__file__).with_name("check_sqcd_two.py")))
op, h, df, wg = [two[k] for k in ("op", "h", "df", "wg")]
close = two["close"]


def projected(D):
    _, s, v = np.linalg.svd(D)
    return v[s<1.e-9].conj().T, np.sqrt(np.prod(s[s>1.e-9]))


def leading(w):
    a, pa = projected(h)
    b, pb = projected(df)
    y = np.einsum("xi,aij->xaj", w, wg)
    Y = np.zeros((24, 32), complex)
    for x in range(2):
        Y[x*12:(x+1)*12, x*16:(x+1)*16] = np.kron(np.eye(4), y[x])
    X = a.conj().T@Y@b
    # One quaternionic column. Unit unbroken profile on the other line.
    G = X.conj().T@X
    close(G, np.eye(2)*G[0, 0])
    return G[0, 0]*pa*pb


def extracted(w):
    # Fourier extraction at y^2 for the full free doubled form plus insertions.
    # Complex evaluation multiplies both chiral Yukawa blocks by the same z.
    A = op["sqcd_matrix"](h, df, w, wg, 1., summed=True)
    B = op["sqcd_matrix"](h, df, w, wg, 0., summed=True)
    z = np.exp(1j*np.pi*np.arange(13)/13)
    return np.mean([two["first"](B+t*(A-B), 3)/t**2 for t in z])


class Response(TestCase):
    def test_odd_sign(self):
        w = two["w"].real
        p = leading(w)
        self.assertGreater(p.real, 1.e-10)
        close(extracted(w)/p, 1., 1.e-7)
        v = two["w"].imag
        c = leading(v)
        # The continuation has conjugated scalar coordinates.
        exact = p-c-1j*(leading(w+v)-p-c)
        close(extracted(w+1j*v)/exact, 1., 1.e-7)

    def test_skew_gaussian(self):
        R = sp.Matrix([[4, 2], [-1, 3]])
        C = sp.Matrix([[2, 1], [1, 1]])
        x, y = sp.symbols("x y")
        v = sp.Matrix([x, y])
        # E[w_i bar w_j] is (R^-1)_ij. Test all monomials of each degree.
        s, t = sp.symbols("s t")
        u = sp.Matrix([s, t])
        Q = (u.T*R.inv()*v)[0].expand()
        G = R.inv().T*C*R.inv()
        self.assertNotEqual(G, R.inv()*C*R.inv().T)
        for L in range(1, 4):
            src = (Q**(2*L)/factorial(2*L)).expand()
            form = ((u.T*C*u)[0]/2)**L
            gen = sum(p*src.diff(s, i, t, j).subs({s: 0, t: 0})
                      for (i, j), p in sp.Poly(form, s, t).terms())
            self.assertEqual(sp.expand(gen-((v.T*G*v)[0]/2)**L), 0)

    def test_flavor_average(self):
        for b in [1, 2, 3]:
            x = sp.symbols("a:"+str(b*b))
            A = sp.Matrix(b, b, x)
            for j in range(1, 4):
                power = sp.Poly(A.det()**j, *x)
                norm = sum(c**2*sp.prod(factorial(i) for i in p)
                           for p, c in power.terms())
                self.assertEqual(norm, sp.prod(sp.Rational(factorial(j+i), factorial(i))
                                               for i in range(b)))
                self.assertEqual(factorial(b*j) % norm, 0)

    def test_energy_insertion(self):
        # A radial model with positive D interaction. Each scale response
        # acts on the same Lebesgue measure. Check at the integrand level
        # modulo the radial integration-by-parts derivative.
        x = sp.Symbol("x")
        n, f, p, D = 8, 2, 12, 6
        a, b = 2*x, 3*x**2
        L = lambda P: sp.expand((-2*n-2*f+2*a+4*b)*P-2*x*P.diff(x))
        E = sp.Integer(1)
        for k in range(1, D+1):
            E = sp.expand(((p+2*k)*E-L(E))/(2*k))
        import scipy.integrate as si
        for k in range(D+1):
            q = p+2*k
            # Work with each polynomial monomial via stable positive integrals.
            def integral(i):
                return si.quad(lambda r: r**(n+f+q//2-1+i)*np.exp(-2*r-3*r*r),
                               0., 12., epsabs=1.e-10, epsrel=2.e-14)[0]
            moment = sum(float(c)*integral(i) for (i,), c in sp.Poly(E, x).terms())
            close(moment/integral(0), float(k == 0), 2.e-7)


if __name__ == "__main__":
    main()
