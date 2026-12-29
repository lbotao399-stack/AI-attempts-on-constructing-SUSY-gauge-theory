"""Exact interacting comparison on all polynomial zero modes of one SU(2) model.

All fields, both chiralities and the rigid spinor are indeterminates.
There is one fundamental pair and a singlet, with a complex cubic vertex.
Use python3 -I -B -W error check_interactions.py.
"""
from itertools import combinations, product
from pathlib import Path
from runpy import run_path
import unittest

import sympy as sp

here = Path(__file__).resolve().parent
alg = run_path(str(here / "graded.py"))
Poly, variables, unit = (alg[k] for k in ("Poly", "variables", "unit"))
gamma, chir, charge = run_path(str(here.parent / "check_ward_mass_response.py"))["donor_spin"]()
q = sp.QQ_I
ii = q(0, 1)
g = q(2)
spin, color, matter = range(4), range(3), range(5)
directions = range(4)
chiral = (1, -1)
proj = {s: (sp.eye(4)+s*chir)/2 for s in chiral}


def add(terms):
    return sum(terms, Poly())


def mat(m, v):
    return [add(v[j]*q.from_sympy(m[i, j]) for j in range(len(v)) if m[i, j])
            for i in range(m.rows)]


def dot(u, v):
    return add(a*b for a, b in zip(u, v, strict=True))


def pair(u, m, v):
    return dot(u, mat(m, v))


def rep():
    # Action by left multiplication by i/2, j/2, k/2 on quaternions.
    # The last real basis vector is a singlet.
    adj = [sp.Matrix(3, 3, lambda i, j: sp.LeviCivita(i, a, j)) for a in color]
    ts = []
    for a in color:
        t = sp.zeros(5)
        t[0, 1+a], t[1+a, 0] = -1, 1
        t[1:4, 1:4] = adj[a]
        ts.append(t/2)
    return adj, ts


def covariant(a_mu, ts, v):
    w = [mat(t, v) for t in ts]
    return [add(a_mu[b]*w[b][j] for b in color) for j in range(len(v))]


def kinetic(a, ts, eta):
    return add(pair(eta[i], charge*gamma[mu], eta[j])*a[mu][b]*q.from_sympy(t)
               for mu in directions for b in color
               for (i, j), t in ts[b].todok().items())


class ZeroModes(unittest.TestCase):
    def test_full_polynomial(self):
        self.full_polynomial(True)

    def test_semidirect_cubic(self):
        self.full_polynomial(False)

    def full_polynomial(self, mass):
        adj, ts = rep()
        for a in color:
            self.assertEqual(ts[a-2]*ts[a-1]-ts[a-1]*ts[a-2], ts[a])

        # Rescale lambda = sqrt(2) L, z = sqrt(2) Z. No roots in any coefficient.
        n = 26
        odd, even = variables(32, n)
        a = [even[3*m:3*m+3] for m in directions]
        u = {1: even[12:17], -1: even[17:22]}
        z = even[22:]
        lam = [odd[4*b:4*b+4] for b in color]
        psi = [odd[12+4*i:16+4*i] for i in matter]
        h = mat(chir, z)
        v = [pair(z, charge*d, z)*2 for d in gamma]
        zs = {s: mat(proj[s], z) for s in chiral}
        f = {(m, p): covariant(a[m], adj, a[p])
             for m, p in product(directions, repeat=2)}
        du = {(s, m): covariant(a[m], ts, u[s])
              for s in chiral for m in directions}
        mu = [pair(u[-1], t, u[1])*ii for t in ts]
        # Differentiate the invariant superpotential instead of entering its vertices.
        pot, w, hess = {}, {}, {}
        for s, row in u.items():
            k = 12 if s == 1 else 17
            pot[s] = (dot(row[:4], row[:4])*(unit(n)*q(1, s)*int(mass)+row[4]*q(2, -s))*(q(1)/2)
                      + row[4]*row[4]*row[4]*(q(1, 2*s)/3))
            w[s] = [pot[s].even(k+i) for i in matter]
            hess[s] = [[w[s][i].even(k+j) for j in matter] for i in matter]
            for t in ts:
                self.assertFalse(pair(row, t, w[s]))

        # S0 with ordinary derivatives zero. Covariant derivatives and F survive.
        fy = add(pair(lam[b], charge*proj[s], psi[i])*mat(ts[b], u[-s])[i]*(-ii*s*g)
                 for s in chiral for b in color for i in matter)
        fw = add(pair(psi[i], charge*proj[s], psi[j])*hess[s][i][j]
                 for s in chiral for i in matter for j in matter)*(q(1)/4)
        action = (-add(dot(t, t) for t in f.values())*(q(1)/(4*g*g))
                  + kinetic(a, adj, lam)*(q(1)/2) + kinetic(a, ts, psi)*(q(1)/4)
                  - add(dot(du[-1, m], du[1, m]) for m in directions)
                  - dot(mu, mu)*(g*g/2) - dot(w[-1], w[1]) + fy + fw)

        # Table (2), as a derivation on the entire polynomial, no Leibniz shortcuts.
        qa = [pair(z, charge*gamma[m], lam[b])*(2*g)
              for m in directions for b in color]
        qu = [pair(z, charge*proj[s], psi[i])*(-2*ii*s)
              for s in chiral for i in matter]
        ql = [add(f[m, p][b]*mat(gamma[m]*gamma[p], z)[r]
                  for m, p in combinations(directions, 2))*(2/g)
              - h[r]*mu[b]*(2*ii*g) for b in color for r in spin]
        qp = [add((add(mat(proj[s]*gamma[m], z)[r]*du[s, m][i] for m in directions)
                   + zs[s][r]*w[-s][i])*(-4*ii*s) for s in chiral)
              for i in matter for r in spin]
        odd_rows, even_rows = ql+qp, qa+qu

        if not mass:
            # Homogeneous cubic superpotential: 3R weights of A, u+, u-,
            # the commuting SUSY ghost, gluino and quark. A spectral or
            # Jacobian cancellation is not required for the classical test.
            signs = [1, 1, -1, -1]
            wc = [0]*12 + [2]*5 + [-2]*5
            zz = [3*s for s in signs]
            wa = [3*s for s in signs]*3 + [-s for s in signs]*5

            def weights(y, ghost=1):
                out = set()
                for mask, exps in y:
                    left = sum(w for j, w in enumerate(wa) if (1 << j) & mask)
                    right = sum(v*w for v, w in zip(exps, wc+[ghost*m for m in zz], strict=True))
                    out.add(left+right)
                return out

            self.assertEqual(weights(action), {0})
            for qfield, weight in zip(even_rows+odd_rows, wc+wa, strict=True):
                self.assertEqual(weights(qfield), {weight})
            for bilinear in v:
                self.assertEqual(weights(bilinear), {0})
            self.assertNotEqual(weights(qa[0], ghost=-1), {0})

        def susy(y):
            return (add(d*y.odd(j) for j, d in enumerate(odd_rows))
                    + add(d*y.even(j) for j, d in enumerate(even_rows)))

        self.assertTrue(susy(fy))
        self.assertTrue(susy(fw))
        self.assertFalse(susy(action))
        # Test Q^2 with the variational derivative taken directly on the full S0.
        for m in directions:
            for b in color:
                self.assertFalse(susy(qa[3*m+b])+2*add(v[p]*f[p, m][b] for p in directions))
        for s in chiral:
            for i in matter:
                j = (0 if s == 1 else 5)+i
                self.assertFalse(susy(qu[j])+2*add(v[p]*du[s, p][i] for p in directions))
        for j, row in enumerate(odd_rows):
            gluino = j < 12
            start = j-j % 4
            r = j % 4
            eta, indices, rep_t = ((lam, color, adj) if gluino else (psi, matter, ts))
            marked = [action.odd(start+i) for i in spin]
            correction = (4*h[r]*dot(h, marked) if gluino else
                          -16*add(zs[s][r]*dot(zs[-s], marked) for s in chiral))
            self.assertTrue(correction)
            column = [eta[i][r] for i in indices]
            b = (j if gluino else j-12)//4
            drift = 2*add(v[p]*covariant(a[p], rep_t, column)[b] for p in directions)
            self.assertFalse(susy(row)+drift+correction, j)
        print(f"SU(2) constant fields: {len(action)} monomials, 54 field squares, "
              "all four rigid components, over Q(i).")


if __name__ == "__main__":
    unittest.main(verbosity=2)
