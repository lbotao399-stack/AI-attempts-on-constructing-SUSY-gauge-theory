"""Exact checks for bv.md, matter_bv.md and the physical rigid-ghost complex.

Run from any directory with python3 -I -B -W error check_bv.py.
No formal trace, infinite-volume hypothesis or analytic bound is tested.
"""
from itertools import combinations, product
from pathlib import Path
from runpy import run_path
import unittest

import sympy as sp

G, CHI, C = run_path(str(Path(__file__).resolve().parents[1] /
                         "check_ward_mass_response.py"))["donor_spin"]()
I = sp.eye(4)
Z = sp.zeros(4)
P = {s: (I + s * CHI) / 2 for s in (-1, 1)}
B = {s: -sp.I * s * sp.sqrt(2) for s in P}
E = tuple(product(range(2), repeat=2))


def exterior_sign(word):
    return (-1)**sum(a > b for a, b in combinations(word, 2))


def at_weight(weight):
    """Augmented Koszul matrices and actual cycle coordinates at fixed weight."""
    def fits(edges):
        used = [0] * 4
        for i, j in edges:
            used[i] += 1
            used[2+j] += 1
        return all(i <= j for i, j in zip(used, weight))

    faces = [[w for w in combinations(E, k) if fits(w)] for k in range(5)]
    matrices = [sp.zeros(0, 1)]
    for prev, curr in zip(faces, faces[1:]):
        m = sp.zeros(len(prev), len(curr))
        for col, w in enumerate(curr):
            for j in range(len(w)):
                m[prev.index(w[:j]+w[j+1:]), col] = (-1)**j
        matrices.append(m)
    matrices.append(sp.zeros(len(faces[-1]), 0))
    return faces, matrices


def representatives(weight):
    """The table in physical.md, independent of the boundary matrices."""
    x, y = weight[:2], weight[2:]
    if not any(x) or not any(y):
        return 0, {(): 1}
    rows = [[(i, 0), (i, 1)] for i in range(2)]
    cols = [[(0, j), (1, j)] for j in range(2)]
    for a, b, lines in ((x, y, rows), (y, x, cols)):
        if ((sum(a) == 1 and min(b) >= 1) or weight == (1, 1, 1, 1)):
            edge1, edge2 = lines[a.index(1)]
            return 1, {(edge1,): 1, (edge2,): -1}
        if a == (1, 1) and min(b) >= 2:
            out = {}
            for i, j in product(range(2), repeat=2):
                w = (lines[0][i], lines[1][j])
                out[tuple(sorted(w))] = (-1)**(i+j) * exterior_sign(w)
            return 2, out
    return -1, {}


class SpinAndGhosts(unittest.TestCase):
    def test_full_spin_symbol(self):
        self.assertEqual(C.T, -C)
        self.assertEqual(CHI.T*C, C*CHI)
        cg = [C*g for g in G]
        for i, j, k, l in product(range(4), repeat=4):
            # Cubic adjoint cancellation and the independent matter identity (3).
            self.assertEqual(sum(m[i,j]*m[k,l] + m[i,k]*m[l,j] + m[i,l]*m[j,k]
                                 for m in cg), 0)
            rhs = -sum((C*P[-s])[i,k]*(C*P[s])[j,l]
                       + (C*P[-s])[i,l]*(C*P[s])[j,k] for s in P)
            self.assertEqual(sum(m[i,j]*m[k,l] for m in cg)/2, rhs)
        for i in range(4):
            for j in range(i, 4):
                b = (I.col(i)*I.row(j)+I.col(j)*I.row(i))/(1+int(i == j))
                v = [sp.trace(m*b) for m in cg]
                ml = 4 * CHI*b*CHI.T
                mp = -8 * (P[1]*b*P[-1].T + P[-1]*b*P[1].T)
                self.assertEqual(ml, ml.T)
                self.assertEqual(mp, mp.T)
                if i < 2 <= j:
                    self.assertEqual(ml*C, -sum((v[a]*G[a] for a in range(4)), Z))
                    self.assertEqual(mp, 2*ml)  # CHI flips one index on mixed pairs
                for mu, g in enumerate(G):
                    self.assertEqual(sp.trace(C*g*CHI*b), 0)
                    for r, t in combinations(range(4), 2):
                        self.assertEqual(sp.trace(C*g*G[r]*G[t]*b),
                                         int(mu == r)*v[t] - int(mu == t)*v[r])
                    kin = sum(((g*f-f*g)*b*C*f for f in G), Z)
                    self.assertEqual(kin + 2*v[mu]*I + ml*C*g/2, Z)
                    for s, p in P.items():
                        self.assertEqual(-4*p*g*b*C*p + 2*v[mu]*p + p*mp*C*g/2, Z)
                        self.assertEqual(sp.trace(C*p*g*b), v[mu]/2)
                        self.assertEqual(sp.trace(C*p*b), 0)
                for s, p in P.items():
                    self.assertEqual(sum((p*g*b*C*g for g in G), Z),
                                     -2*p*b*C*P[-s])

    def test_matter_interactions(self):
        g = sp.Symbol("g", positive=True)
        for s in P:
            b, d, e = B[s], -2*B[-s], 2*B[s]
            a, other = sp.I*s*g/sp.sqrt(2), -sp.I*s*g/sp.sqrt(2)
            kappa = -2*sp.I*g
            vals = [b*d + 4, d/2 + B[-s], d/2 - 2*other/g,
                    a*d-2*g, -sp.I*g**2*s*b+kappa*s*a, a*B[-s]+g,
                    e-2*b, e*B[-s]-4, -2*g*d+8*other,
                    kappa*sp.I*s*b+4*s*a]
            self.assertTrue(all(sp.simplify(x) == 0 for x in vals))
            # Wrong free phase at fixed Yukawa coupling must be detected.
            self.assertNotEqual(sp.simplify(-sp.sqrt(2) - 2*other/g), 0)

    def test_graded_link_square(self):
        # Ordered color words. Both V_x and V_y are odd. The transporter is even.
        # Variables with different labels anticommute as scalars, not as matrices.
        u = sp.Matrix([[1, 2], [1, 3]])
        colors = [sp.Matrix([[0, 1], [-1, 0]]), sp.diag(sp.I, -sp.I)]
        zero = sp.zeros(2)
        x, y = colors + [zero, zero], [zero, zero] + colors
        du = [a*u + u*b for a, b in zip(x, y)]
        for i, j in combinations(range(4), 2):
            got = -x[i]*du[j] + x[j]*du[i] + du[i]*y[j] - du[j]*y[i]
            want = u*(y[i]*y[j]-y[j]*y[i]) - (x[i]*x[j]-x[j]*x[i])*u
            self.assertEqual(got, want)
            if i == 0 and j == 1:
                self.assertNotEqual(got, zero)
        self.assertNotEqual(x[0]*du[2] + du[0]*y[2], zero)

    def test_ghost_cohomology(self):
        # Capacities >= 2 yield the same matrices. Check every chamber including
        # absent rows and columns, then count multiplicities at higher weights.
        by_degree = [0]*5
        for w in product(range(3), repeat=4):
            chains, ds = at_weight(w)
            target, cycle = representatives(w)
            for k in range(5):
                self.assertTrue((ds[k]*ds[k+1]).is_zero_matrix)
                dim = len(chains[k]) - ds[k].rank() - ds[k+1].rank()
                self.assertEqual(dim, int(k == target), (w, k))
                by_degree[k] += dim
                if k == target:
                    vec = sp.Matrix([cycle.get(face, 0) for face in chains[k]])
                    self.assertTrue((ds[k]*vec).is_zero_matrix)
                    self.assertEqual(ds[k+1].row_join(vec).rank(), ds[k+1].rank()+1)
        self.assertEqual(by_degree, [17, 17, 2, 0, 0])
        counts = {}
        for w in product(range(11), repeat=4):
            k, _ = representatives(w)
            if k >= 0:
                key = k, sum(w)-k
                counts[key] = counts.get(key, 0) + 1
        for j in range(11):
            self.assertEqual(counts.get((0, j), 0), 2*(j+1)-int(j == 0))
            self.assertEqual(counts.get((1, j), 0), 4*max(0, j-1)+int(j == 3))
            self.assertEqual(counts.get((2, j), 0), 2*max(0, j-3))

    def test_finite_energy_cut(self):
        # Two independent Fermi oscillators at a=1, H=5, P_3=3 in a Pauli basis.
        f = sp.Matrix([[0, 1], [0, 0]])
        parity = sp.diag(1, -1)
        q = (sp.sqrt(8)*sp.kronecker_product(f, sp.eye(2)),
             sp.sqrt(2)*sp.kronecker_product(parity, f))
        self.assertTrue(all(a*b+b*a == Z for a, b in product(q, repeat=2)))
        self.assertTrue(all(a*b.H+b.H*a == (8 if i == 0 else 2)*int(i == j)*I
                            for i, a in enumerate(q) for j, b in enumerate(q)))
        ext = []
        for i in range(4):
            ext.append(sp.kronecker_product(*([parity]*i + [f] + [sp.eye(2)]*(3-i))))
        x, y = sp.Matrix([2, -3]), sp.Matrix([1, 4])
        sig = (sp.eye(2), sp.Matrix([[0, 1], [1, 0]]),
               sp.Matrix([[0, -sp.I], [sp.I, 0]]), parity)
        p = (5, 0, 0, 3)
        a = sum((u*z+v*z.H for u, v, z in zip(x, y, q)), Z)
        b = sum((k*e.T - (x.T*s*y)[0]*e for k, e, s in zip(p, ext, sig)), sp.zeros(16))
        grading = sp.kronecker_product(parity, parity)
        d = sp.kronecker_product(a, sp.eye(16)) + sp.kronecker_product(grading, b)
        h = sp.kronecker_product(grading, ext[0])/p[0]
        self.assertTrue((d*d).is_zero_matrix)
        self.assertEqual(h*d+d*h, sp.eye(64))
        self.assertFalse((a*a).is_zero_matrix)  # dropping translation ghosts fails
        self.assertEqual(sp.trace(grading), 0)


if __name__ == "__main__":
    unittest.main(verbosity=2)
