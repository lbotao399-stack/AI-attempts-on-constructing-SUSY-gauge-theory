"""Finite replays of the massive blocks, holonomy weights and marked rows.

All tests use the same positive-exponent and cut-spin conventions as the
regulator. Numerical comparisons are finite checks, not asymptotic proofs.
"""
from itertools import combinations, combinations_with_replacement
import math
import os
from pathlib import Path
from runpy import run_path
import unittest

os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

import numpy as np
import sympy as sp

here = Path(__file__).resolve().parent
loc = run_path(str(here / "check_localization.py"))
op, close = loc["op"], loc["close"]
ga, chir, c = loc["ga"], loc["chir"], loc["c"]
I = sp.eye(4)
pp = {s: (I+s*chir)/2 for s in (1, -1)}
b = {s: -sp.I*s*sp.sqrt(2) for s in pp}


def slash(p):
    return sum((w*g for w, g in zip(p, ga)), sp.zeros(4))


def flat_symbols(n, theta):
    # Use sine squared directly, also for arbitrarily small scalar angles.
    sites = np.array(list(np.ndindex((n,)*4)))
    p = ((sites+n//2) % n-n//2)*(2*np.pi/n) + np.array(theta)/n
    scalar = 4*np.sum(np.sin(p/2)**2, axis=1)
    b0 = scalar/2-1
    s = np.sum(np.sin(p)**2, axis=1)
    norm = np.hypot(np.sqrt(s), b0)
    spin = (1+b0/norm)/2
    sel = b0 < 0
    spin[sel] = s[sel]/(2*norm[sel]*(norm[sel]-b0[sel]))
    return spin, scalar


def relative(n, delta, angle):
    m = delta/n
    mu = m/2
    spin, _ = flat_symbols(n, np.pi+np.array(angle))
    _, scal = flat_symbols(n, angle)
    spin0, _ = flat_symbols(n, np.pi)
    _, scal0 = flat_symbols(n, 0.)
    def ls(s):
        return np.sum(np.log(mu*mu+(1-mu*mu)*s))
    return math.exp(ls(spin)-ls(spin0)), math.exp(np.sum(np.log((scal0+m*m)/(scal+m*m))))


class Massive(unittest.TestCase):
    def test_full_pair_including_schur_pole(self):
        # Twist one genuine real two-plane. In the second test the spin cut
        # cancels completely and D has eight exact zero modes.
        n = 2
        v = n**4
        x = np.array(list(np.ndindex((n,)*4)))
        for theta in [np.array([1.2, -.7, .09, 2.6]), np.full(4, np.pi)]:
            u = np.exp(1j*(x == n-1)*theta)[..., None, None]
            d, _ = op["overlap"](op["realify"](u), (n,)*4)
            if theta[0] == np.pi:
                self.assertEqual(np.linalg.matrix_rank(d, tol=1.e-10), len(d)-8)
            e = np.eye(len(d))
            cc = op["spin_lift"](op["C"], v, 2)
            for mu in [.12, .5, 1., 2., 4.]:
                full = np.block([[cc @ (d+mu*e), mu*cc], [mu*cc, (mu-1)*cc]])
                dm = mu*e+(1-mu)*d
                inv = np.linalg.inv(cc @ dm)
                pair = np.block([[(mu-1)*inv, -mu*inv], [-mu*inv, (d+mu*e) @ inv]])
                close(pair @ full, -np.eye(2*len(d)))
                close(pair, -pair.T)
                comb = np.hstack((e, e))
                close(comb @ pair @ comb.T, -(e-d) @ inv)
                close((full @ pair)[:len(d), :len(d)], -e)
                sign, logpf = op["log_pfaffian"](full)
                sign2, check = op["log_pfaffian"](cc @ dm)
                close([sign, sign2], [1, 1])
                close(logpf, check)
                det = 0.
                for a in (theta, -theta):
                    s, _ = flat_symbols(n, a+np.pi)
                    det += np.sum(np.log(mu*mu+(1-mu*mu)*s))
                close(logpf, det)

    def test_contact_current_and_massive_projector(self):
        # Every entry of the coincident ghost polarization. Use derivative
        # symbols d=ip with momenta satisfying the vertex conservation law.
        p = sp.Matrix([2, -3, 5, 1])
        k = sp.Matrix([1, 4, -2, 3])
        h = -p-k
        mass = sp.Rational(7, 3)
        norm = p.dot(p)+mass**2
        op_p = sp.I*slash(p)+mass*I
        op_m = -sp.I*slash(p)+mass*I
        spin = -op_m*c.inv()/norm
        ucov = sp.Matrix([[0, 1], [1, 0]])/norm
        for i, j in combinations_with_replacement(range(4), 2):
            z = I.col(i)+I.col(j)
            q_u = sp.Matrix.vstack(*[b[s]*z.T*c*pp[s] for s in pp])
            def q_v(r):
                return sp.Matrix.hstack(*[b[s]*pp[s]*sp.I*slash(r)*z
                                         + b[-s]*mass*pp[-s]*z for s in pp])
            self.assertEqual((q_u*spin+ucov*q_v(-p).T).expand(), sp.zeros(2, 4))
            v = (-sp.I*(z.T*c*slash(p)*z)[0]).expand()
            mat = sum((pp[s]*z*z.T*pp[-s].T for s in pp), sp.zeros(4))
            self.assertEqual((q_u*q_v(p)-v*sp.eye(2)).expand(), sp.zeros(2))
            eom = 2*mat*c*op_p
            self.assertEqual((q_v(p)*q_u-v*I-eom).expand(), sp.zeros(4))
            self.assertEqual((eom*spin).expand(), -2*mat)
            for ix, s in enumerate(pp):
                varied = (k.dot(h+p)-mass**2)*b[-s]*z.T*c*pp[-s] + q_v(k).col(ix).T*c*op_p
                expected = (-b[s]*z.T*c*slash(k)*slash(h)*pp[-s]
                            + sp.I*mass*b[s]*z.T*c*slash(h)*pp[s])
                self.assertEqual((varied-expected).expand(), sp.zeros(1, 4))
            # A differentiating ghost on the inside of Q^2 adds a row
            # from the transferred momentum, exactly as in Ward limit (7).
            deriv = (q_v(p+h)-q_v(p))*q_u
            pred = sum((-2*sp.I*pp[s]*slash(h)*z*z.T*c*pp[s] for s in pp), sp.zeros(4))
            self.assertEqual((deriv-pred).expand(), sp.zeros(4))
        w = sp.sqrt(p[:3, :].dot(p[:3, :])+mass**2)
        s = c*ga[3]
        kernel = (w*ga[3]+sp.I*slash(p[:3, :])-mass*I)*c.inv()/(2*w)
        proj = (s*kernel).expand()
        self.assertEqual(proj, proj.H)
        self.assertEqual((proj*proj-proj).expand(), sp.zeros(4))
        self.assertEqual(proj.trace(), 2)
        self.assertEqual(proj.rank(), 2)
        for t in pp:
            self.assertEqual(s*pp[t].conjugate()*s, pp[-t])
            self.assertEqual(b[t].conjugate(), b[-t])

    def test_critical_and_logarithmic_weights(self):
        w = np.array([.3, .5, -.4, .2])
        for n in (2, 4, 8, 12):
            for delta in (.3, .03, .0001):
                for a in (w, w*delta, w*delta/5, np.full(4, np.pi), np.full(4, 1.e-12)):
                    spin, scal = relative(n, delta, a)
                    y = delta**2/(delta**2+a@a)
                    self.assertLess(spin, 5)
                    self.assertGreater(spin, 0.)
                    self.assertTrue(.1 < scal/y < 5000)
                    if a@a <= .01:
                        self.assertLess(abs(scal/y-1)+abs(spin-1), 5*np.linalg.norm(a)+1.e-10)
                spin, scal = relative(n, delta, w*delta)
                self.assertLess(abs((spin*scal*(1+w@w))**2-1), 4*delta**2)
        # For a single rotation plane the radial distribution is logarithmic.
        # Integrate the actual two-character determinant on fixed angular rays
        # at N=2. Angle cube endpoints vary, the leading log coefficient does not.
        t, weights = np.polynomial.legendre.leggauss(18)
        for ray in (np.array([1., 0., 0., 0.]), w/np.linalg.norm(w)):
            top = np.pi/np.max(np.abs(ray))
            for log_inv in (5, 12, 24):
                delta = np.exp(-log_inv)
                # R = delta exp(u), integrate about the transition and the tail.
                bounds = (-16., -4., 0., 4., np.log(top)+log_inv)
                moments = np.zeros(6)
                for left, right in zip(bounds, bounds[1:]):
                    for u0, weight in zip(t, weights):
                        u = (left+right)/2+(right-left)*u0/2
                        r = delta*np.exp(u)
                        a = r*ray
                        s0, b0 = relative(2, delta, a)
                        s1, b1 = relative(2, delta, -a)
                        y = 1/(1+np.exp(2*u))
                        density = (right-left)*weight*np.exp(4*u)*b0*s0*b1*s1/2
                        moments += density*y**np.arange(6)
                self.assertLess(abs(moments[0]-log_inv), 4.)
                k = np.arange(1, 6)
                close(moments[1:]*(2*k*(k+1)), 1, 4*delta+1.e-6)
                if log_inv == 24:
                    close(moments[1:]*(2*k*(k+1))*log_inv/moments[0], 1, .08)



    def test_actual_ward_splitting_on_cut_momenta(self):
        """Fourier form of Ward (5),(17), keeping BOTH endpoint averages."""
        gam = op["GAMMA"]
        def cliff(q):
            return sum(w*g for w, g in zip(q, gam))
        def leaf(f):
            return sum(f[i, j]*(gam[i] @ gam[j]) for i, j in combinations(range(4), 2))
        modes = ((1, -2, 0, 2), (1, -2, 3, -2), (0, 0, 0, 0))
        for mode in modes:
            last = None
            for n in (8, 16, 64, 256, 1024, 4096):
                a = 1/n
                k = np.array(mode)*2*np.pi*a
                p = np.array([1., 3., -1., -3.])*np.pi*a
                h = -k-p
                q = np.expm1(1j*k)
                avg = 1+q.conj()/2
                v = np.array([.4, -.15, -.7, .85])
                f = (np.outer(q, v)-np.outer(v, q))/a
                if not any(mode):
                    # The constant gauge part is also allowed.
                    f = np.triu(np.ones((4, 4)), 1)
                    f = f-f.T
                bar = f*np.outer(avg, avg)
                cbar = leaf(bar)
                force = -(q.conj() @ f)*avg
                mism = (1j*np.sin(k)) @ bar-force
                close(mism, ((-q.conj()*(np.cos(k/2)**2-1)) @ f)*avg)
                # q^c wedge bar = 0. The current differentiation probes k+p.
                for i, j, l in combinations(range(4), 3):
                    close(np.sin(k[i])*bar[j, l]+np.sin(k[j])*bar[l, i]
                          + np.sin(k[l])*bar[i, j], 0)
                wilson = -cliff((np.expm1(1j*(h+p)) @ f)*(1+np.exp(1j*(h+p)))/2)
                close(wilson, cliff(force))
                wr = 2*np.sum(np.sin(p/2)**2)-1
                central = cliff(1j*np.sin(p))
                twice_d = np.eye(4)+(wr*np.eye(4)+central)/np.hypot(wr, np.linalg.norm(np.sin(p)))
                product = cbar @ cliff((np.expm1(1j*k)*np.expm1(1j*p)
                                        - np.expm1(-1j*k)*np.expm1(-1j*p))/2)
                b_force = cliff(mism)
                b_product = -product
                b_dirac = cbar @ (twice_d-central)
                divergence = cbar @ cliff(1j*np.sin(k+p))
                close((divergence+b_force+b_product+b_dirac)/a, (cbar @ twice_d-wilson)/a)
                # Bounds tested on physical Fourier coefficients; nonzero
                # leading constants and the relative powers of a are resolved.
                size = np.array([np.linalg.norm(t)/a for t in (b_product, b_force, b_dirac)])
                if last is not None and n >= 1024:
                    self.assertTrue(np.all(size <= last*np.array([.064, .064, .251])+2.e-10))
                last = size
                if any(mode):
                    self.assertTrue((size > 0).all())
                else:
                    close(size[:2], 0)


if __name__ == "__main__":
    unittest.main(verbosity=2)
