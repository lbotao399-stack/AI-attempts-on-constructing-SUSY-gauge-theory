"""Slab integrals for heat_positive.md by scalar Gaussian moments.

Use the time-direction model with the other three directions already
removed, and an arbitrary real quadratic scalar potential. The mass
vertices still couple the two chiralities through the hopping kernels.
No sampling of scalar configurations or Pfaffian signs is involved.
"""
from functools import cache
from itertools import combinations, product
from math import pi
from pathlib import Path
from runpy import run_path
from unittest import TestCase, main

import numpy as np

ops = run_path(str(Path(__file__).with_name("heat_overlap.py")))
op = ops["op"]


def blocks(n, u, t, holonomy):
    """Return the heat constant, L propagator and scalar moments.

    The holonomy is None for an open slab. In both cases scalar K has
    diagonal t+2 because each open end has one Gaussian cap. The real
    color space has r dimensions, and a scalar in every dimension.
    """
    R = np.eye(1) if holonomy is None else holonomy
    return blocks_r(n, u, t, holonomy, len(R))


def blocks_r(n, u, t, holonomy, r):
    v = np.tile(np.eye(r), (n, 4, 1, 1))
    end = n if holonomy is not None else n-1
    if holonomy is not None:
        v[-1, 3] = holonomy
    heat = ops["heat"](v, (1, 1, 1, n), u, (0, 1, 2) if end == n else range(4))
    reduced = np.arange(4*r*n).reshape(n, 2, 2, r)[:, :, 0].ravel()
    D = heat.D[np.ix_(reduced, reduced)]
    # Spin degeneracy is exact even in a nontrivial orthogonal holonomy.
    np.testing.assert_allclose(heat.D[np.ix_(reduced+r, reduced+r)], D, atol=1e-13)
    np.testing.assert_allclose(heat.D[np.ix_(reduced+r, reduced)], 0, atol=1e-13)
    Z = np.exp(heat.log_heavy)*np.linalg.det(D)
    G = np.linalg.inv(D)-np.eye(len(D))
    K = (t+2)*np.eye(n*r)
    for j in range(end):
        h = (j+1) % n
        I, J = slice(j*r, j*r+r), slice(h*r, h*r+r)
        K[I, J] -= v[j, 3]
        K[J, I] -= v[j, 3].T
    W = pi**(n*r)/np.linalg.det(K)
    return Z, G, W, np.linalg.inv(K)


def moments(B):
    """Wick expansion by the permanent. Repeated entries are allowed."""
    @cache
    def moment(I, J):
        if len(I) != len(J):
            return 0
        if not I:
            return 1
        return sum(B[I[0], j]*moment(I[1:], J[:k]+J[k+1:]) for k, j in enumerate(J))
    return moment


def chiral(n, u, t, mass, y, power, holonomy=None):
    # M(x) = mass + y*phi(x)^power, with power one for a neutral field
    # and two for a field carrying the real sign of a component group.
    z, g, w, B = blocks(n, u, t, holonomy)
    A = np.eye(2*n)+g*np.tile([mass, np.conj(mass)], n)
    g = np.linalg.solve(A, g)
    moment = moments(B)
    value = 0j
    for k in range(n+1):
        choices = list(combinations(range(n), k))
        for I, J in product(choices, repeat=2):
            ids = [2*i for i in I]+[2*j+1 for j in J]
            value += (abs(y)**(2*k)*np.linalg.det(g[np.ix_(ids, ids)])
                      *moment(I*power, J*power))
    return w*z*np.linalg.det(A)*value


def sqcd_terms(n):
    # Cauchy-Binet expansion of det(1+G M). M is the gauge Yukawa matrix
    # on one neutral gluino and a charged real plane. Per chiral block:
    # [[0, a, b], [a, 0, 0], [b, 0, 0]], a=i*y*bar(phi_2), b=-i*y*bar(phi_1)
    options = [((), (), (), 1)]
    for i in (1, 2):
        for I, J in [((0,), (i,)), ((i,), (0,))]:
            options.append((I, J, (2-i,), (-1)**(i-1)))
        for j in (1, 2):
            options.append(((0, i), (0, j), (2-i, 2-j), -(-1)**(i+j)))
    result = []
    for part in product(options, repeat=2*n):
        plus = tuple(2*(k//2)+z for k in range(0, 2*n, 2) for z in part[k][2])
        minus = tuple(2*(k//2)+z for k in range(1, 2*n, 2) for z in part[k][2])
        if len(plus) != len(minus):
            continue
        I = [3*k+i for k, row in enumerate(part) for i in row[0]]
        J = [3*k+i for k, row in enumerate(part) for i in row[1]]
        sign = np.prod([s for _, _, _, s in part])
        result.append((J, I, minus, plus, sign))
    return result


def abelian(n, u, t, y, theta, terms, sample=None):
    R = None
    if theta is not None:
        a, b = np.cos(theta), np.sin(theta)
        R = np.array([[a, -b], [b, a]])
    U = None if R is None else np.eye(1)
    z0, g0, _, _ = blocks(n, u, t, U)
    z1, g1, w, B = blocks_r(n, u, t, R, 2)
    g = np.zeros((6*n, 6*n), dtype=complex)
    l = [j for j in range(6*n) if j % 3 == 0]
    p = [j for j in range(6*n) if j % 3 != 0]
    g[np.ix_(l, l)], g[np.ix_(p, p)] = g0, g1
    moment = moments(B)
    val = 0j
    # Vectorize equal-length minors.
    groups = {}
    for I, J, m, q, sign in terms:
        a, b, c = groups.setdefault(len(I), ([], [], []))
        a.append(I)
        b.append(J)
        c.append(sign*abs(y)**(2*len(m))*moment(m, q))
    for k, (rows, cols, coeffs) in groups.items():
        if k:
            det = np.linalg.det(g[np.array(rows)[:, :, None], np.array(cols)[:, None, :]])
            val += np.dot(det, coeffs)
        else:
            val += sum(coeffs)
    if sample is not None:
        # Compare selected terms separately using a direct determinant test
        # after restoring *all* unbalanced scalar monomials by direct mass insertion.
        M = np.zeros_like(g)
        for j in range(n):
            row = 1j*y*np.conj([sample[j, 1], -sample[j, 0]])
            for s, Y in enumerate((row, row.conj())):
                a = 6*j+3*s
                M[a, a+1:a+3] = M[a+1:a+3, a] = Y
        v = np.tile(np.eye(2), (n, 4, 1, 1))
        if R is not None:
            v[-1, 3] = R
        free = np.ones((n, 4, 1, 1))
        axes = range(4) if R is None else range(3)
        L = ops["heat"](free, (1, 1, 1, n), u, axes)
        Q = ops["heat"](v, (1, 1, 1, n), u, axes)
        T = np.array([[[0., -1.], [1., 0.]]])
        Pf = op["sqcd_matrix"](L.D, Q.D, sample, T, y)
        ph, log = op["log_pfaffian"](Pf)
        np.testing.assert_allclose(z0*z1*np.linalg.det(np.eye(6*n)+g@M),
                                   ph*np.exp(log+L.log_heavy+Q.log_heavy), rtol=1e-11)
    return w*z0*z1*val


class Slabs(TestCase):
    def test_chiral_and_sign(self):
        for u, t, m, y, q in [(0.13, 0.7, 0.5j, 0.9, 1),
                              (0.07, 1.1, -0.31+0.2j, 1.1, 2)]:
            z = np.exp(-6*u)
            one = pi/(2+t)/z*(abs(1+z*m)**2+z*z*y*y*(1 if q == 1 else 2)/(2+t)**q)
            A = np.array([1]+[chiral(n, u, t, m, y, q)/one**n for n in range(1, 7)])
            np.testing.assert_allclose(A.imag, 0, atol=1e-10)
            np.testing.assert_allclose(A[1], 1, atol=1e-12)
            hankel = A[np.add.outer(np.arange(4), np.arange(4))]
            spectrum = np.linalg.eigvalsh(hankel)
            self.assertGreater(spectrum.min(), -1e-11)
            for n in (2, 4, 6):
                phases = [1] if q == 1 else [1, -1]
                Z = np.mean([chiral(n, u, t, m, y, q, np.array([[p]]))/one**n for p in phases])
                self.assertLess(abs(Z.imag), 1e-10)
                self.assertGreaterEqual(Z.real+1e-11, A[n].real)
                self.assertGreaterEqual(A[n].real+1e-11, 1)
                print("power", q, "n", n, "Z and L in site units", Z.real, A[n].real)
            print("Hankel eigenvalues", spectrum)

    def test_charged_pair(self):
        u, t, y = 0.09, 1.7, 0.81-0.2j
        a = abelian(1, u, t, y, None, sqcd_terms(1))
        # |1 - sum_i (Y_i)^2 exp(-12u)|^2 has one mixed surviving correction.
        c = np.exp(18*u)*(pi/(t+2))**2*(1+4*abs(y)**4*np.exp(-24*u)/(t+2)**2)
        np.testing.assert_allclose(a, c, atol=1e-12)
        col = sqcd_terms(2)
        sample = np.array([[0.3+0.1j, -0.2j], [-1.2+0.73j, 1.+0.9j]])
        L = abelian(2, u, t, y, None, col, sample)/c**2
        A = [abelian(2, u, t, y, 2*pi*j/32, col, sample if j == 3 else None)/c**2
             for j in range(32)]
        # Exact harmonic average for the cyclic subgroups and a convergence
        # comparison for the U(1) integral.
        print("two-site charged pair, L", L.real)
        for k in (2, 4, 8, 16, 32):
            Z = np.mean(A[::32//k])
            self.assertGreaterEqual(Z.real+1e-10, L.real)
            self.assertLess(abs(Z.imag), 1e-10)
            print(k, "holonomies, Z", Z.real)
        self.assertGreaterEqual(L.real+1e-10, 1)
        self.assertLess(abs(np.mean(A[::2])-np.mean(A)), 1e-8)


if __name__ == "__main__":
    main()
