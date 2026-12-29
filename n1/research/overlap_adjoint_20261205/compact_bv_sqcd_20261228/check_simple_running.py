"""One-loop and normalization identities for simple_running.md."""
from pathlib import Path
from runpy import run_path
import unittest

import numpy as np
import sympy as sp

HERE = Path(__file__).resolve().parent
spin = run_path(str(HERE/"check_simple_flux.py"))
Simple = run_path(str(HERE/"lie_data.py"))["Simple"]
GAMMA, CI, slash = (spin[key] for key in ("gamma", "ci", "slash"))
C = CI.inv()
I4 = sp.eye(4)


def model(q, n, z):
    # Coupling has small analytic step corrections. Both stationary
    # endpoints oscillate. The wave error even changes with the displacement.
    j = np.arange(n+1)
    ratios = np.array([3, 9, 27, 9, 3])[j[:-1] % 5]
    b = 54/(8*np.pi**2)
    x = 1000+b*np.r_[0, np.cumsum(np.log(ratios))]
    end = (-1.)**j/5
    beta = x+end+z+np.log1p(z/x)/500
    dbeta = 1+1/(500*(x+z))
    p = (j % 5)/beta
    dp = -p*dbeta/beta
    j0 = np.cos(1.25*j)+np.sin(0.18*j)
    u = b*np.log(ratios)+np.diff(j0)
    llambda = np.diff(p)+u/beta[1:]
    dllambda = np.diff(dp)-u*dbeta[1:]/beta[1:]**2
    # The two normalizations of the same fixed bare pair
    log_pair = 2*llambda[q:].sum()
    dlog = 2*dllambda[q:].sum()
    err = dlog-2*(dbeta[-1]/beta[-1]-dbeta[q]/beta[q])
    return x, beta, u, log_pair, dlog, err, j0, llambda


class TestSimpleRunning(unittest.TestCase):
    def test_adjoint_trace(self):
        for typ, w, val in (("A1", [1], 8), ("A2", [1, 0], 18),
                            ("A3", [1, 0, 0], 32), ("C2", [1, 0], 24),
                            ("G2", [1, 0], 28), ("F4", [0, 0, 0, 1], 78),
                            ("E8", [0]*6+[1, 0], 248)):
            s = Simple(typ)
            l = s.irrep(w)
            self.assertEqual(2*l.dimension*s.hdual, l.trace_index*val)

    def test_pole(self):
        design = list(spin["design"]())
        verts = [sp.I*g/2 for g in GAMMA]
        moments = []
        for u in design:
            # Radius one. Differentiate the inverse i slash(k)/2 + mass
            # by the two inverse identities, before inserting either vertex.
            kinv = -sp.I*sp.sqrt(2)*slash(u)
            self.assertEqual((sp.I*slash(u)*kinv/(2*sp.sqrt(2))).applyfunc(sp.expand), I4)
            def numerator(dd):
                return sum((v*kinv*dd*kinv*v for v in verts), sp.zeros(4)).applyfunc(sp.expand)
            m = numerator(I4)
            w = numerator(sp.I*GAMMA[0]/2)
            self.assertEqual(m, 4*I4)
            self.assertEqual(w, (sp.I*(GAMMA[0]-u[0]*slash(u))).applyfunc(sp.expand))
            moments.append((m+2*sp.I*GAMMA[0]*w).trace()/4)
        self.assertEqual(sum(moments)/len(design), 3)
        self.assertEqual(3*2*sp.pi**2/(2*sp.pi)**4, 3/(8*sp.pi**2))

    def test_wick(self):
        g5 = GAMMA[0]*GAMMA[1]*GAMMA[2]*GAMMA[3]
        for v in [sp.Matrix([1, 2, 2, -3]), sp.Matrix([1, 0, 0, 0])]:
            k = slash(v)*CI/v.dot(v)**2
            def wick(a, b):
                return sp.expand((a*k*b*k.T).trace()/2)
            self.assertEqual(wick(C, C)*v.dot(v)**3, 2)
            for i in (1, -1):
                for j in (1, -1):
                    a, b = [C*(I4+h*g5)/2 for h in (i, j)]
                    self.assertEqual(wick(a, b)*v.dot(v)**3, int(i != j))
        # Independent slot factors cancel exactly in the reference change.
        a, rho, scale, h0, hq, b0, bq, kq = sp.symbols("a r L h0 hq b0 bq K", positive=True)
        field = a**4/scale*(hq/h0)**2*b0/(kq*bq)
        distance = rho*a/scale
        value = field**2*rho**2/(hq**4*distance**2)
        self.assertEqual(value, a**6*b0**2/(h0**4*kq**2*bq**2))

    def test_steps(self):
        for n in (1, 64, 1023, 16384, 131072):
            for q in (0, n//2, 3*n//4):
                x, beta, u, log_pair, deriv, err, j0, llambda = model(q, n, 2.3)
                self.assertAlmostEqual(u[q:].sum(), x[-1]-x[q]+j0[-1]-j0[q], delta=3e-6)
                comp = model(q, n, 2.3+1e-12j)[3]
                self.assertAlmostEqual(deriv, comp.imag/1e-12, delta=1e-15)
                self.assertLess(abs(err)*x[q]**2, 24)
                discrepancy = llambda[q:].sum()-np.log(beta[-1]/beta[q])
                self.assertLess(abs(discrepancy)*x[q], 12)
                self.assertAlmostEqual(log_pair+2*llambda[:q].sum(), 2*llambda.sum())
        print("Open line slope 3/(8 pi^2) per Casimir, two mixed Wick terms,"
              " variable ratios through 131072 steps")


if __name__ == "__main__":
    unittest.main()
