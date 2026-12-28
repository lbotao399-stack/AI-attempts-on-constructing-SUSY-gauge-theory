"""Two-site orbit chart and the continuum scalar/spinor ghost normalization."""
from pathlib import Path
from runpy import run_path
from unittest import TestCase, main

import numpy as np
from scipy.linalg import expm

aux = run_path(str(Path(__file__).with_name("check_principal_spinors.py")))
mat, q0, fixed = [aux["q"][key] for key in ("skew", "z", "fixed")]
C, gamma = aux["C"], aux["gamma"]
t = np.kron(np.eye(2), mat)
m = t[:7]
q0 = q0.ravel()
U0 = np.eye(10)[:, fixed]@aux["normal"]()
p = np.array([.05, -.13, .08, -.06, -.03, .13])
y = np.array([.24, -.12, .17, -.04, .21, .14])
rng = np.random.default_rng(39581)
b0, b1 = .15*rng.normal(size=(2, 7))


def close(x, y=0., tol=5.e-8):
    np.testing.assert_allclose(x, y, atol=tol, rtol=tol)


def stack(z):
    return np.r_[z.real, z.imag]


def to_complex(v):
    x, y = np.split(v, 2)
    return x+1j*y


def mu(z, T=t):
    return (1j*z.conj()@T@z).real


def polar(a):
    w, v = np.linalg.eigh(a.conj().T@a)
    return a@(v/np.sqrt(w))@v.conj().T, np.sqrt(np.prod(w))


def frames(p):
    # D-flat section with a varying vertical rotation. Fix the sole moment
    # inside the two-plane using an imaginary tangent of the reference q0.
    v = q0+U0@to_complex(p)
    a = m[0]@q0
    k = mu(v)[0]
    df = mu(v+1j*a)[0]-k
    q = expm(1.47*p[2]*m[0])@(v-1j*a*k/df)
    E, d = polar((m@q).T)
    U, _ = polar(U0-E@(E.conj().T@U0))
    return q, E, U, d


def site(s, n, p, v, b):
    q, E, U, _ = frames(p)
    return stack(expm(np.tensordot(n, m, axes=1))@(s*q+U@to_complex(v)+1j*E@b/s))


def diff(f, p):
    eps = 1.5e-4
    def delta(e):
        return (f(p+e)-f(p-e))/2
    return np.stack([(8*delta(e)-delta(2*e))/(6*eps)
                     for e in eps*np.eye(len(p))], axis=1)


def root(s, theta):
    return site(s, theta[:7], theta[7:13], np.zeros(6), theta[13:])


def other(s, theta, p=p):
    return site(s, theta[:7], p, theta[7:13], theta[13:])


class Projection(TestCase):
    def test_geometry(self):
        q, E, U, _ = frames(p)
        close(mu(q))
        close(E.conj().T@U)
        close(t[7:]@U)
        close(U.conj().T@U, np.eye(3))
        close(E.conj().T@E, np.eye(7))
        close(t[7:]@q)
        close(mu(to_complex(site(3., np.zeros(7), p, y, b1)))[7:])
        # The section is deliberately not horizontal.
        dq = diff(lambda v: frames(v)[0], p)
        self.assertGreater(np.linalg.norm(E.conj().T@dq), 1.)

    def test_two_site_jacobians(self):
        _, E, U, d = frames(p)
        dq = diff(lambda v: frames(v)[0], p)
        a = U.conj().T@dq
        volume = np.sqrt(np.linalg.det((a.conj().T@a).real))
        hroot = np.r_[np.zeros(7), p, b0]
        hother = np.r_[np.zeros(7), y, b1]
        w, w1 = rng.normal(size=(2, 20))
        err = 1.e2
        for s in [32., 128., 512.]:
            J = diff(lambda theta: root(s, theta), hroot)
            K = diff(lambda theta: other(s, theta), hother)
            droot = np.linalg.solve(J, w)
            dep = diff(lambda p: other(s, hother, p), p)
            dother = np.linalg.solve(K, w1-dep@droot[7:13])
            pv = U.conj().T@to_complex(w1-w)
            alpha = max(np.linalg.norm(droot[:13]), np.linalg.norm(dother[:7]))
            self.assertLess(s*alpha, 12.)
            # Include the shared change of q. Dropping it misses the root row.
            lost = np.linalg.solve(K, w1)
            self.assertGreater(np.linalg.norm(to_complex(lost[7:13])-pv), .2)
            cur = (abs(abs(np.linalg.det(J))/(d*s**6*volume)-1.)
                   + abs(abs(np.linalg.det(K))/d-1.)
                   + np.linalg.norm(to_complex(dother[7:13])-pv))
            self.assertLess(cur, err/2.8)
            self.assertLess(cur*s, 6.)
            err = cur

    def test_ghost_normalization(self):
        # Linear transformation of one Fourier mode in the physical convention.
        z = rng.normal(size=4)+1j*rng.normal(size=4)
        k = rng.normal(size=4)
        ik = 1j*np.tensordot(k, gamma, axes=1)
        v = z@C@ik@z
        pp = np.diag([1., 1., 0., 0.])
        pm = np.eye(4)-pp
        b = -1j*np.sqrt(2.)
        scalar = np.array([b*z@C@pp, -b*z@C@pm])
        spinor = np.stack((b*pp@ik@z, -b*pm@ik@z), axis=1)
        H = -2*(np.outer(pp@z, pm@z)+np.outer(pm@z, pp@z))
        close(scalar@spinor, -v*np.eye(2))
        close(spinor@scalar+v*np.eye(4), -H@C@ik)
        close(scalar@H)
        # Scaling from lattice ghost, q* and M_psi.
        for a in [.25, .093, .03]:
            close((a**2.5/np.sqrt(2))**2*4*H/(2*a)/a**4, H)
            close(a*2*v/(2*a), v)

    def test_subtracted_zero_mode(self):
        n = 7
        d = rng.normal(size=(n, n))
        d = d-d.T
        P = np.eye(n)-np.ones((n, n))/n
        d = P@d@P
        Q = np.eye(n)-np.outer(np.ones(n), np.eye(n)[0])
        close(P@Q, P)
        close(d@Q, d)
        f = rng.normal(size=n)
        close(np.trace(P@np.diag(f)@d@P))
        close(np.trace(Q@np.diag(f)@d@Q))


if __name__ == "__main__":
    main()
