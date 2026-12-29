"""Differentiate the lift, eliminating xi only after marking both entries."""
from pathlib import Path
from runpy import run_path
from unittest import TestCase, main

import numpy as np
from scipy.linalg import expm, expm_frechet

mods = run_path(str(Path(__file__).with_name("check_heat_lift.py")))
G, C, J, gr, close = (mods[s] for s in ("G", "C", "J", "gr", "close"))
Poly = gr["Poly"]
one = gr["unit"](0)
z = gr["variables"](8, 0)[0]  # eta, xi
eta, xi = z[:4], z[4:]
rng = np.random.default_rng(2158)
K, L, M = (.25*mods["random_generator"](rng, J) for _ in range(3))
heat = mods["action"]["heat"]["from_hermitian"]
lift = mods["lift"]["kinetic"]


def expo(x):
    term = out = one
    for j in range(1, 5):
        term = (1./j)*(term*x)
        out = out+term
    return out


def quad(X, y):
    return sum((complex(X[i, j])*y[i]*y[j]
                for j in range(len(y)) for i in range(j)), Poly())


def second(A, B, D):
    n = len(A)
    T = np.tile(A, (3, 3))*0
    for j in range(3):
        T[j*n:(j+1)*n, j*n:(j+1)*n] = A
    T[:n, n:2*n], T[n:2*n, 2*n:] = B, D
    return expm(T)[:n, 2*n:]


def integrate(word):
    return Poly({(m & 15, ()): c for (m, _), c in word.items() if m >> 4 == 15})


A = quad(lift(K, J, G), z)
D = expo(A)
h = heat(K, G, 1.)
inv = float(np.exp(-h.log_heavy))*expo(-quad(C@h.D, eta))


def cond(word):
    return inv*integrate(D*word)


def size(x):
    return max(map(abs, x.values()), default=0.)


class Contact(TestCase):
    def test_odd(self):
        self.assertLess(size(cond(one)-one), 1e-13)
        f = quad(C@h.D, eta)
        B = np.linalg.inv(np.eye(4)+expm(2*K))
        change = (1j*J)@(B@J)@(1j*J).T
        self.assertGreater(np.linalg.norm(change), .1)
        for i in range(4):
            self.assertLess(size(cond(A.odd(i))-f.odd(i)), 1e-12)
            for j in range(4):
                prod = cond(A.odd(i)*A.odd(j))-f.odd(i)*f.odd(j)
                self.assertLess(size(prod-complex(change[i, j])*one), 1e-12)
                # Apply d_i after d_j to the full exponential.
                total = cond(A.odd(j).odd(i)+A.odd(i)*A.odd(j))
                self.assertLess(size(total-f.odd(j).odd(i)-f.odd(i)*f.odd(j)), 1e-12)
        print("conditional fermion equation contact norm", np.linalg.norm(change))

    def test_even(self):
        a, b = (quad(J@expm_frechet(2*K, 2*x, compute_expm=False), xi)
                for x in (L, M))
        ab = quad(J@(second(2*K, 2*L, 2*M)+second(2*K, 2*M, 2*L)), xi)
        connected = cond(a*b)-cond(a)*cond(b)
        self.assertGreater(size(connected), .005)
        mixed = cond(ab)+connected

        def eff(s, t):
            hst = heat(K+s*L+t*M, G, 1.)
            return float(hst.log_heavy)*one+quad(C@hst.D, eta)

        u = 0.00045
        def diff(v):
            return (1./(4*v*v))*(eff(v, v)-eff(v, -v)-eff(-v, v)+eff(-v, -v))
        self.assertLess(size(diff(u)-mixed), 1e-7)
        self.assertLess(size(diff(2*u)-mixed), 1e-7)
        self.assertLess(size((.5/u)*(eff(u, 0)-eff(-u, 0))-cond(a)), 1e-7)
        print("mixed log force, connected term, finite difference error",
              size(mixed), size(connected), size(mixed-diff(u)))


if __name__ == "__main__":
    main()
