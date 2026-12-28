"""Direct checks of singlet spectra and the chiral descendant calculation."""
from fractions import Fraction
from math import exp, pi, sqrt
from pathlib import Path
from runpy import run_path
from unittest import TestCase, main

import numpy as np
from scipy.integrate import quad_vec
from scipy.special import kv

here = Path(__file__).parent
s = run_path(str(here/"higgs_spectra.py"))
h = run_path(str(here/"higgs.py"))
keys = s["LABELS"]


def vector(d):
    return np.array([d[k] for k in keys])


def close(x, y, eps=1.e-10):
    np.testing.assert_allclose(x, y, rtol=eps, atol=eps)


def numeric_spectral(r, x):
    # u=y^2/r^2, y=2mr+v^2, with du and the scalar propagator.
    def f(v):
        y = 2*r*sqrt(x)+v*v
        return (vector(s["fixed"]((y/r)**2, x))
                *y**2*kv(1, y)*v/(pi*pi*r**4))

    return quad_vec(f, 0., 11., epsrel=1.e-12, epsabs=1.e-15)[0]


def boost(v):
    g = 1/sqrt(1-v@v)
    m = np.eye(4)
    m[0, 0], m[1:, 0], m[0, 1:] = g, g*v, g*v
    m[1:, 1:] += g*g/(1+g)*np.outer(v, v)
    return m


class Spectra(TestCase):
    def test_components_and_equation(self):
        rng = np.random.default_rng(5489072)
        for c, f in ((1, 2), (2, 3), (3, 5)):
            m = h["Vacuum"](*h["dflat"](c, f))
            for _ in range(5):
                p = rng.normal(size=4)
                u, w, _ = m.susy(p, h["unit"][0])
                _, v, _ = m.susy(p, h["unit"][1])
                a = rng.normal(size=m.nb)+1j*rng.normal(size=m.nb)
                F, _, D = m.slots(p)
                f12, f13, f14, f23, f24, f34 = F@a
                B = np.array([f23, -f13, f12])
                E = np.array([f14, f24, f34])
                U = np.stack([(r@a)[:4*m.d].reshape(-1, 4)[:, :2]
                              for r in (w, v)], axis=-1)
                close(-np.linalg.det(U), (D@a)**2-np.sum((B-E)**2, axis=0))
                for z in h["unit"][2:]:
                    _, lower, _ = m.susy(p, z)
                    close(lower[:4*m.d].reshape(m.d, 4, -1)[:, :2], 0.)
                act = (v@u)[:4*m.d].reshape(m.d, 4, -1)[:, :2]
                # Original complex spin map and equation, before diagonalization.
                X = np.einsum("ai,ilm->alm", m.mass[:m.d, m.d:], m.xi[:, :2])
                eq = np.einsum("il,alm->aim", np.linalg.inv(h["c"]),
                               m.spin(p)[:4*m.d].reshape(m.d, 4, -1))[:, :2]
                close(act, 2*X-np.array([2, 1])[:, None]*eq)

    def test_polarizations(self):
        rng = np.random.default_rng(19087)
        eta = np.diag([1., -1., -1., -1.])
        sigma = np.array([(h["c"]@h["gamma"][3]@g@np.linalg.inv(h["c"]))[:2, :2]*1j
                          for g in h["gamma"][:3]])

        def spin(p):
            return p[0]*np.eye(2)+np.einsum("i,ijk->jk", p[1:], sigma)

        def dot(a, b):
            return a@eta@b

        for _ in range(80):
            m = rng.uniform(.12, 3)
            B, C = [boost(rng.uniform(-.5, .5, 3)) for _ in range(2)]
            p, k = m*B[:, 0], m*C[:, 0]
            u = dot(p+k, p+k)
            wt = s["weights"](u, m*m)
            ev, ep = [], []
            for e in B[:, 1:].T:
                for f in C[:, 1:].T:
                    ev.append(dot(p, k)*dot(e, f)-dot(e, k)*dot(f, p))
                    ep.append(np.linalg.det(np.array([p, k, e, f])))
            close(2*np.dot(ev, ev), wt["V"])
            close(2*np.dot(ep, ep), wt["P"])
            close(np.dot(ev, ep), 0.)
            close(np.linalg.det(spin(p)), m*m)
            pol = (np.linalg.det(spin(p+k))-np.linalg.det(spin(p))-np.linalg.det(spin(k)))/2
            close(pol, wt["L"])
            close(wt["top"], np.linalg.det(2*spin(p+k))*pol)
            close(wt["top"], sum(wt[k] for k in ("V", "P", "A", "J")))

    def test_position_and_spectral(self):
        for r, x in [(.6, 0.), (1., .003), (1., .4), (.1, 7.3), (3., 1.2), (1., 18.)]:
            expected = vector(s["separated"](r, x))
            measured = numeric_spectral(r, x)
            np.testing.assert_allclose(measured, expected, rtol=4.e-10, atol=1.e-14)

    def test_beta_weights(self):
        for a in (3, 4, 5, 9, 13, 31):
            coeff = s["ratios"](a)
            self.assertEqual(coeff["top"], sum(coeff[k] for k in ("V", "P", "A", "J")))
            self.assertEqual(coeff["top"], 4*coeff["L"])
            # z=(1-t^2)/4 absorbs the two-body phase space.
            val = quad_vec(lambda t: 2*t*t*(1-t*t)**(a-1)
                           *vector(s["weights"](1., (1-t*t)/4)),
                           0., 1., epsrel=1.e-13)[0]
            val = val*a*4.**(-a)/(16*pi*pi)
            theory = [exp(s["log_coefficient"](k, a)) for k in keys]
            np.testing.assert_allclose(val, theory, rtol=1.e-12, atol=0)
        coeff = s["ratios"](13)
        self.assertEqual(coeff["J"]/coeff["top"], Fraction(221, 496))

    def test_mixed_position(self):
        for model in [("U", 1, 2), ("SU", 2, 3), ("SO", 2, 3)]:
            m = s["lv"]["Model"](*model)
            ell, r = 1.7, 1000.
            cstar = s["one_mass_constant"](m)
            a = m.n-m.d

            # Change variables y=r*sqrt(lambda)/ell in the exact Gamma law.
            # Apply Wick at r=1 for scaled mass y. Remove the leading r powers.
            def integrand(y):
                f = exp(-m.d*(ell*y/r)**6/(16*pi*pi))
                return 2*a*cstar*ell**(2*a)*y**(2*a-1)*f*vector(s["separated"](1., y*y))

            computed = quad_vec(integrand, 0., 125., epsrel=1.e-12)[0]
            target = np.array([exp(s["log_coefficient"](k, a, ell, cstar, True)) for k in keys])
            np.testing.assert_allclose(computed, target, rtol=3.e-10, atol=0)
            print(*model, "largest position coefficient error", max(abs(computed/target-1)))


if __name__ == "__main__":
    main()
