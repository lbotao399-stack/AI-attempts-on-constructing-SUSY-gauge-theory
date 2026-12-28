"""Exact finite-row formulas with complex masses and AP seam signs."""
from functools import cache
from itertools import product
from pathlib import Path
from runpy import run_path
from unittest import TestCase, main

import numpy as np
from scipy.linalg import block_diag

check = run_path(str(Path(__file__).with_name("check_layers.py")))
G, C, J, op, lay, close, pf = (check[k] for k in ("G", "C", "J", "op", "lay", "close", "pf"))
g = op["GAMMA"][3].real
V = np.hstack([np.eye(2), -np.eye(2)])/np.sqrt(2)
Vp = np.hstack([np.eye(2), np.eye(2)])/np.sqrt(2)
mass = lambda z: op["CP"]*z+op["CM"]*np.conj(z)


def spin_row(steps, M, W=3.):
    """Skew matrix of one open site, plus maps onto crossing generators."""
    A = lay["local_kinetic"](W*G, J, G, steps)
    A[:8, :8] += np.tile(mass(M), (2, 2))
    Z = []
    for j, t in enumerate(steps):
        z = np.zeros((4, len(A)))
        for s in [j, j+1]:
            if s < len(steps):
                i = 8*(s+1)
                z[:2, i+4:i+8] += np.sqrt(2*t)*V
                z[2:, i:i+4] += np.sqrt(2*t)*V
        Z.extend(z)
    B = lay["reflection"](G, C, g, len(steps))
    close(A, -B.T@A.conjugate()@B)
    return A, np.array(Z), np.array(Z)@B


def row(steps, M, W=3.):
    A, Z, Y = spin_row(steps, M, W)
    n = len(Z)
    F = np.vstack((Z, Y[::-1]))
    K = -F@np.linalg.solve(A, F.T)

    @cache
    def coeff(mask):
        if not mask:
            return 1
        i = (mask & -mask).bit_length()-1
        rest = mask ^ (1 << i)
        t = 0
        while rest:
            j = (rest & -rest).bit_length()-1
            rest ^= 1 << j
            left = mask ^ (1 << i) ^ (1 << j)
            t += (-1)**((left & ((1 << j)-1)).bit_count())*K[i, j]*coeff(left)
        return t

    P = np.zeros((2**n, 2**n), dtype=complex)
    for j in range(2**n):
        rev = int(f"{j:0{n}b}"[::-1], 2)
        for i in range(2**n):
            if not (i.bit_count()+j.bit_count()) % 2:
                P[i, j] = coeff(i | (rev << n))
    P *= pf(A)*2**(2-4*len(steps))
    close(P, P.T.conjugate())
    return P


def direct(steps, values, transports, anti=True):
    n = len(values)
    T = np.roll(np.eye(n), -1, axis=0)*np.asarray(transports)[:, None]
    if anti:
        T[-1, 0] *= -1
    H = np.kron(np.eye(n), 3*G)-np.kron(T, G@(np.eye(4)-g)/2)
    H -= np.kron(T.T, G@(np.eye(4)+g)/2)
    A = lay["local_kinetic"](H, np.kron(np.eye(n), J), np.kron(np.eye(n), G), steps)
    A[:8*n, :8*n] += np.tile(block_diag(*(mass(x) for x in values)), (2, 2))
    return pf(A)*2.**(n*(2-4*len(steps)))


class Row(TestCase):
    def test_bond(self):
        steps = [.13, .27, .54]
        m = len(steps)
        for plus in (-1, 1):
            A, Z, Y = spin_row(steps, .23j)
            if plus == 1:
                Z = Z@np.kron(np.eye(len(A)//4), G)
                Y = Z@lay["reflection"](G, C, g, m)
            M = np.zeros(A.shape)
            projector = (np.eye(4)+plus*g)/2
            for j, t in enumerate(steps):
                for a, b in product(range(j, min(m, j+2)), repeat=2):
                    i, k = 8+8*a, 8+8*b
                    M[i:i+4, k+4:k+8] += 2*t*plus*G@projector
                    M[k+4:k+8, i:i+4] -= 2*t*plus*G@projector
            close(Y.T@Z, M)

    def test_trace(self):
        rng = np.random.default_rng(537)
        diff = 0
        for steps, n in (([.1], 2), ([.37], 4), ([.17], 6), ([.02, .08], 2)):
            values = .72*(rng.normal(size=n)+1j*rng.normal(size=n))
            X = [row(steps, x) for x in values]
            parity = np.array([i.bit_count() % 2 for i in range(len(X[0]))])
            for choice in ((1,)*n, tuple(rng.choice([-1, 1], n))):
                T = np.eye(len(parity))
                for x, s in zip(X, choice, strict=True):
                    T = T@(x*s**parity)
                z = direct(steps, values, choice)
                close(np.trace(T), z)
                wrong = direct(steps, values, choice, anti=False)
                close(np.trace(T*(-1)**parity), wrong)
                diff += abs(wrong-z) > 1e-8
        self.assertGreater(diff, 3)
        print("AP and periodic traces distinct in", diff, "trials")

    def test_haar(self):
        steps = [.11]
        for n in (2, 4):
            m = .7+.42j
            x = row(steps, m)
            pick = [i for i in range(len(x)) if not i.bit_count() % 2]
            T = x[np.ix_(pick, pick)]
            z = np.trace(np.linalg.matrix_power(T, n))
            mean = np.mean([direct(steps, [m]*n, s) for s in product((-1, 1), repeat=n)])
            close(z, mean)
            self.assertGreaterEqual(z.real, x[0, 0].real**n-1e-9)
            close(x[0, 0], np.exp(lay["onsite_log_pf"]([[m]], [steps])))


if __name__ == "__main__":
    main()
