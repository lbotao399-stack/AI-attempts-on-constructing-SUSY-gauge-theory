"""Finite checks of the compact torus and free supercharge calculations.

Run python3 -I -B -W error check_maxwell.py. The continuum estimates in the
notes are not tested by the finite identities here.
"""
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
from runpy import run_path
import os
import unittest

os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

import numpy as np
import sympy as sp

here = Path(__file__).resolve().parent
op = run_path(str(here / "overlap.py"))
ga, chir, c = run_path(str(here.parent / "check_ward_mass_response.py"))["donor_spin"]()
I = sp.eye(4)
planes = list(combinations(range(4), 2))


def close(a, b, tol=1.e-10):
    np.testing.assert_allclose(a, b, atol=tol, rtol=tol)


def graph(n):
    d = np.zeros((6*n**4, 4*n**4))
    cells = (n,)*4
    for x, pos in enumerate(np.ndindex(cells)):
        dst = [np.ravel_multi_index(tuple((t+int(j == mu)) % n for j, t in enumerate(pos)),
                                   cells) for mu in range(4)]
        for k, (i, j) in enumerate(planes):
            d[6*x+k, 4*x+i] = d[6*x+k, 4*dst[i]+j] = 1
            d[6*x+k, 4*x+j] = d[6*x+k, 4*dst[j]+i] = -1
    return d


class Maxwell(unittest.TestCase):
    def test_flux_sheet_and_weak_order(self):
        n = 2
        d = graph(n)
        p = d @ np.linalg.pinv(d)
        v = (n**4-1)/(2*n**4)
        close(p.diagonal(), v)
        close(p @ p, p)
        close(p, p.T)
        for k, (i, j) in enumerate(planes):
            a = np.zeros((n**4, 4))
            for x, pos in enumerate(np.ndindex((n,)*4)):
                a[x, j] = pos[i]/n**2
                if pos[i] == n-1:
                    a[x, i] = -pos[j]/n
            h = np.tile(np.eye(6)[k]/n**2, n**4)
            close(h@h, 1)
            close(p @ h, 0)
            close((d @ a.ravel()-h) % 1, 0)
        # Independent Wick contraction on the actual projection at order g^2.
        # Cov(X_i X_j, X_l^4) = 12 P_il P_jl P_ll.
        rng = np.random.default_rng(31)
        f, b = rng.normal(size=(2, len(p)))
        q, r = p@f, p@b
        kappa = 31/7
        wilson = sum(u*w*(12*z/48-2*kappa/2) for u, w, z in zip(q, r, p.diagonal()))
        clover = wilson - (3/12)*sum(z*(f[i]*r[i]+b[i]*q[i])
                                      for i, z in enumerate(p.diagonal()))
        close(wilson, (v/4-kappa)*(q@r))
        close(clover, (-v/4-kappa)*(q@r))
        # Check the coefficients directly by series expansion.
        a, x = sp.symbols("a x")
        scalar = 2*(1-sp.cos(a*x/sp.sqrt(2)))/a**2
        self.assertEqual(sp.series(scalar, a, 0, 4).removeO(), x**2/2-a**2*x**4/48)
        sine = sp.sqrt(2)*sp.sin(a*x/sp.sqrt(2))/a
        self.assertEqual(sp.series(sine, a, 0, 4).removeO(), x-a**2*x**3/12)

    def test_actual_cut_lattice_symbols(self):
        dims = (4, 2, 2, 2)
        v = int(np.prod(dims))
        dr, gap = op["overlap"](np.ones((v, 4, 1, 1)), dims)
        self.assertGreater(gap, 1.)
        sites = np.array(list(np.ndindex(dims)))
        for k in sites:
            theta = 2*np.pi*(k+.5)/np.array(dims)
            mode = np.kron(np.exp(1j*sites@theta)[:, None], np.eye(4))
            value = mode.conj().T @ dr @ mode/v
            sine, b = np.sin(theta), np.sum(1-np.cos(theta))-1
            w = np.sqrt(b*b + sine@sine)
            gamma = sum(m*f for m, f in zip(sine, op["GAMMA"]))
            close(value, (np.eye(4)*(1+b/w)+1j*gamma/w)/2)
            close(np.linalg.inv(value), np.eye(4)-1j*gamma/(w+b))

    def test_reflection_and_helicity(self):
        s = c*ga[3]
        self.assertEqual(s, s.T)
        self.assertEqual(s.conjugate(), s)
        self.assertEqual(s*s, I)
        for i, g in enumerate(ga):
            sign = 1 if i != 3 else -1
            self.assertEqual(s*g.conjugate()*s, sign*g)
            self.assertEqual(s*(c*g).conjugate()*s, -sign*c*g)
        sig = [(sp.I*c*g*s)[:2, :2] for g in ga[:3]]
        for i, j in product(range(3), repeat=2):
            self.assertEqual(sig[i]*sig[j]+sig[j]*sig[i], 2*int(i == j)*sp.eye(2))
        self.assertEqual(sig[0]*sig[1], sp.I*sig[2])
        for u in [(0, 0, 1), (1, 2, 2), (-3, 4, 0)]:
            norm = sp.sqrt(sum(i*i for i in u))
            q = sum((i*g for i, g in zip(u, ga)), sp.zeros(4))
            proj = (s*(ga[3]+sp.I*q/norm)*c.inv()/2).expand()
            self.assertEqual(proj, proj.H)
            self.assertEqual((proj*proj).expand(), proj)
            self.assertEqual(proj.rank(), 2)
            p = sp.eye(2)+sum((i*g for i, g in zip(u, sig)), sp.zeros(2))/norm
            self.assertEqual(p.rank(), 1)
            self.assertEqual(p.H, p)

    def test_local_ward_and_contact(self):
        # The Gaussian cross Ward identity is an identity before projection on
        # separated supports. Use rational momenta and all ten spin polarizations.
        for vec in [(1, -2, 3, 4), (0, 1, 0, -2)]:
            p = sp.Matrix(vec)
            d = sp.Matrix([list(p[i]*I.row(j)-p[j]*I.row(i)) for i, j in planes])
            gauge = d*d.T/p.dot(p)
            slash = sum((m*g for m, g in zip(p, ga)), sp.zeros(4))
            fermion = sp.I*slash*c.inv()/p.dot(p)
            self.assertEqual(gauge*gauge, gauge)
            for i, j in combinations_with_replacement(range(4), 2):
                z = I.col(i)+I.col(j)
                r = sp.Matrix.vstack(*[z.T*c*g for g in ga])
                f_chi = sp.I*d*r
                chi_f = sp.Matrix.hstack(*[ga[u]*ga[v]*z for u, v in planes])
                self.assertTrue((f_chi*fermion+gauge*chi_f.T).expand().is_zero_matrix)
                shift = -sp.I*(z.T*c*slash*z)[0]
                self.assertTrue(((f_chi*chi_f-shift*sp.eye(6))*d).expand().is_zero_matrix)
                h = chir*z
                contact = -sp.I*h*h.T*c*slash
                self.assertEqual((chi_f*f_chi-shift*I).expand(), contact.expand())
                self.assertEqual((contact*fermion).expand(), h*h.T)
                # Independently vary the action with nonconstant profile.
                k = sp.Matrix([2, 0, -1, 1])
                a = sp.Matrix([1, 5, 0, -2])
                field = sp.Matrix([k[u]*a[v]-k[v]*a[u] for u, v in planes])
                gamma_f = sum((field[t]*ga[u]*ga[v] for t, (u, v) in enumerate(planes)),
                              sp.zeros(4))
                # Momentum of rho is -(k+p), and i factors cancel on both sides.
                profile = -k-p
                kinetic = sum((profile[t]*ga[t] for t in range(4)), sp.zeros(4))
                var = -sum((field[t]*((profile[u]+p[u])*r.row(v)
                                       -(profile[v]+p[v])*r.row(u))
                            for t, (u, v) in enumerate(planes)), sp.zeros(1, 4))
                var += (gamma_f*z).T*c*slash
                self.assertEqual(var.expand(), (z.T*c*gamma_f*kinetic).expand())


if __name__ == "__main__":
    unittest.main(verbosity=2)
