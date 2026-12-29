"""Local compact lift and its exact BV shear from compact_flavor.md."""
from fractions import Fraction
from pathlib import Path
from runpy import run_path
from unittest import TestCase, main

import numpy as np
from scipy.linalg import block_diag, expm

here = Path(__file__).parent
bp = run_path(str(here/"check_sqcd_pole.py"))
op, close = bp["op"], bp["close"]
alg = run_path(str(here/"graded.py"))
Poly, variables = alg["Poly"], alg["variables"]
rng = np.random.default_rng(8133)
S = np.array([[0., 1.], [-1., 0.]])


def anti(n):
    x = rng.normal(size=(n, n))+1j*rng.normal(size=(n, n))
    return x-x.conj().T


def add(items):
    return sum(items, Poly())


def diagonal(a):
    return block_diag(a, a)


class Compact(TestCase):
    def test_lift(self):
        r = 3
        d0 = bp["h"]
        D, G, C = [np.kron(np.eye(2*r), t) for t in
                      (d0, op["spin_lift"](op["CHI"], 2, 3),
                       op["spin_lift"](op["C"], 2, 3))]
        Z = np.kron(1j*S, np.eye(24*r))
        n = len(D)
        I = np.eye(n)
        J, E = np.vstack((I, -I)), np.hstack((D, I))
        L = np.hstack((I, I))
        T = np.block([[G@(I-D), G], [G@D, 0*I]])
        B = T-J@G@Z@E
        close(B@B, np.eye(2*n))
        close(L@B, G@L)
        K = block_diag(C@D, -C)
        close(K@B+B.T@K)
        close(np.trace(B), 2*r*bp["index"](d0))
        self.assertGreater(np.linalg.norm(expm(2j*np.pi*T)-np.eye(2*n)), .1)
        close(expm(2j*np.pi*B), np.eye(2*n))
        def mult(x, y):
            return (np.kron((np.eye(2)+1j*S)/2, np.kron(x, np.eye(24)))
                    + np.kron((np.eye(2)-1j*S)/2, np.kron(y, np.eye(24))))
        def lift(m):
            return diagonal(m.real)+B@diagonal(1j*m.imag)
        A = mult(anti(r), anti(r))
        H = mult(anti(r), anti(r))
        close(lift(A@H-H@A), lift(A)@lift(H)-lift(H)@lift(A))
        U, V = expm(anti(r)), expm(anti(r))
        F = mult(U, V)
        close(lift(F)@lift(F), lift(F@F))
        close(lift(F).T@K@lift(F), K)
        close(np.linalg.det(lift(F)), (np.linalg.det(U)*np.linalg.det(V))**4)
        P = np.diag(np.tile(np.repeat([2., -3.], 12), 2*r))
        change = diagonal(P@A.imag)@(B-T)
        close(K@change+change.T@K)
        close(np.trace(change))

    def test_rotation_commutant(self):
        eye = np.eye(4)
        comm = [np.kron(eye, x@y)-np.kron((x@y).T, eye)
                for x in op["GAMMA"] for y in op["GAMMA"]]
        self.assertEqual(np.linalg.matrix_rank(np.vstack(comm)), 14)
        C = op["C"]
        for a in [eye, op["CHI"]]:
            close(C@a, a.T@C)
        # The chiral block -Gamma on the radical at the other corner.
        close(-op["CHI"].T@C+C@op["CHI"])

    def test_canonical_change(self):
        # Hyperbolic (defining and dual) color coordinates, two flavors,
        # one two-spin chirality. All variables are odd, antifields even.
        n, total = 8, 19
        x, theta = variables(total, total)
        v, a, b = x[2*n:]
        V = np.kron(S.astype(int), np.eye(4, dtype=int))
        A = np.kron([[0, 1], [1, 0]], np.eye(4, dtype=int))
        B = np.kron(np.diag([1, -1]), np.eye(4, dtype=int))
        C = np.kron(np.eye(2, dtype=int), np.kron([[0, 1], [1, 0]], S.astype(int)))
        Z = np.diag([1, 1, -1, -1]*2)
        dot = lambda u, w: add(i*j for i, j in zip(u, w, strict=True))
        def mv(m, u):
            return [add(int(t)*q for t, q in zip(row, u) if t) for row in m]
        def axial(u):
            return [a*i+b*j for i, j in zip(mv(A, u), mv(B, u))]
        def vector(u):
            return [v*i for i in mv(V, u)]
        def pair(u, w):
            return Fraction(1, 2)*dot(u, mv(C, w))
        td = [p-q for p, q in zip(theta[:n], theta[n:2*n])]
        F = -Fraction(1, 2)*dot(td, axial(mv(-Z@C, td)))
        def transform(h):
            return add(F.odd(i)*h.even(i)-F.even(i)*h.odd(i)
                       for i in range(total))
        eta, aux = x[:n], x[n:2*n]
        for d in [0, 1]:
            ce = [-2*a*b, -2*v*b, 2*v*a]
            rows = axial([(1-d)*p+q for p, q in zip(eta, aux)])+axial([d*p for p in eta])
            rows = [p+q for p, q in zip(rows, vector(eta)+vector(aux))]
            err = axial(mv(Z, [d*p+q for p, q in zip(eta, aux)]))
            target = [p-q for p, q in zip(rows, err+[-i for i in err])]
            action = d*pair(eta, eta)-pair(aux, aux)
            h2 = (1-d)*a*b*dot(td, mv(V@C, td))
            old = action-dot(theta, rows+ce)+h2
            new = action-dot(theta, target+ce)
            self.assertFalse(transform(transform(transform(old))))
            self.assertFalse(old+transform(old)+Fraction(1, 2)*transform(transform(old))-new)
            self.assertFalse(add(new.odd(i).even(i) for i in range(total)))
            self.assertFalse(add(new.odd(i)*new.even(i) for i in range(total)))


if __name__ == "__main__":
    main()
