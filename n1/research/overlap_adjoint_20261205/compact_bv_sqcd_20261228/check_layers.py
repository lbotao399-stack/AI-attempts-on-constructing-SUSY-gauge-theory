"""Spectral, tridiagonal and ordered Gaussian tests for layers.md."""
from pathlib import Path
from runpy import run_path
from unittest import TestCase, main

import numpy as np
from scipy.linalg import block_diag

root = Path(__file__).resolve().parent
lay = run_path(str(root/"layers.py"))
action = run_path(str(root/"check_heat_action.py"))
pf = action["pf"]
op = action["op"]
G, C = op["CHI"], op["C"]
J = -C@G


def close(x, y, tol=2e-9):
    np.testing.assert_allclose(x, y, atol=tol, rtol=tol)


def check_spin(H, j, g, steps):
    n, m = len(H), len(steps)
    skew = lay["local_kinetic"](H, j, g, steps)
    ratio = lay["ratio"](H, g, steps)
    close(skew.T+skew, 0)
    A = skew[2*n:, 2*n:]
    D = skew[:2*n, 2*n:]/1.
    effective = skew[:2*n, :2*n]+D@np.linalg.solve(A, D.T)
    c = -j@g
    close(effective, block_diag(c@ratio.D, -c))
    phase, logabs = op["log_pfaffian"](A)
    close(phase, 1.)
    close(logabs+(n/2-m*n)*np.log(2), ratio.log_heavy)
    if m <= 6 and n <= 16:
        weyl, _ = lay["kinetic"](H, j, g, steps)
        L = np.eye(1+m)+np.diag([0]+[1]*(m-1), 1)
        V = np.kron(L, np.eye(2*n))
        close(skew, V.T@weyl@V)
        close(pf(lay["covariance"](j, g, m))/2**(n/2-m*n), 1.)
    return effective


class Layers(TestCase):
    def test_schur_and_pivots(self):
        rng = np.random.default_rng(7235)
        n = 0
        for copies in (1, 2, 4):
            j, g = (np.kron(a, np.eye(copies)) for a in (J, G))
            H = action["quaternionic"](rng, j)
            for h in (H, 0*H, 3*g):
                for steps in ([0], [0]*6, [1/3], [1/3]*4, [3., .1, .25], [0, .45]):
                    check_spin(h, j, g, steps)
                    n += 1
        exact = lay["ratio"](3*G, G, [1/3])
        close(exact.D, np.eye(4))
        zero = lay["ratio"](-3*G, G, [1/3])
        close(zero.D, 0)
        print("local, ordered and spectral block comparisons", n)

    def test_mass_mixing(self):
        rng = np.random.default_rng(2681)
        for lists in (([.1], [.2, .27, .36]), ([0, 0], [1/3], [0, .04, .3])):
            n = len(lists)
            M = rng.normal(size=(n, n))+1j*rng.normal(size=(n, n))
            M = M+M.T
            local = [lay["local_kinetic"](3*G, J, G, x) for x in lists]
            A = block_diag(*local)
            F = np.zeros((4*n, len(A)))
            for i in range(n):
                k = sum(map(len, local[:i]))
                F[i::n, k:k+8] = np.hstack([np.eye(4)]*2)
            A += F.T@(np.kron(op["CP"], M)+np.kron(op["CM"], M.conj()))@F
            Z = lay["onsite_log_pf"](M, lists)
            phase, logabs = op["log_pfaffian"](A)
            close(phase, 1.)
            close(logabs+sum((2-4*len(x))*np.log(2) for x in lists), Z)

    def test_actual_lattice(self):
        rng = np.random.default_rng(7239)
        shape = (2, 2, 2, 2)
        t = .04*rng.normal(size=(16, 4))
        c, s = np.cos(t)[..., None, None], np.sin(t)[..., None, None]
        links = c*np.eye(2)+s*np.array([[0, 1], [-1, 0]])
        H = action["heat"]["hermitian_wilson"](links, shape)
        g, j = (op["spin_lift"](a, 16, 2) for a in (G, J))
        check_spin(H, j, g, [.1, .26])
        D, gap = op["overlap"](links, shape)
        upper = np.linalg.norm(H, 2)
        errors = []
        for k in (1, 2, 4):
            steps, bound = lay["dyadic_steps"](gap, upper, k)
            err = np.linalg.norm(lay["ratio"](H, g, steps).D-D, 2)
            self.assertLessEqual(err, bound+3e-13)
            errors.append((len(steps), err, bound))
        print("layers, sign errors and dyadic bounds", errors)

    def test_heat_scaling(self):
        rng = np.random.default_rng(1301)
        H = action["quaternionic"](rng, J)
        u = .7
        target = action["heat"]["from_hermitian"](H, G, u)
        prev = None
        for m in (8, 16, 32, 64):
            t = u/(2*m)
            f = lay["ratio"](H, G, [t]*m)
            err = np.array([np.linalg.norm(f.D-target.D),
                            abs(target.log_heavy-f.log_heavy),
                            abs(f.log_heavy+m*t*t*(H@H).trace()/2-target.log_heavy)])
            if prev is not None:
                close(prev/err, np.array([4, 2, 4]), .04)
            prev = err


if __name__ == "__main__":
    main()
