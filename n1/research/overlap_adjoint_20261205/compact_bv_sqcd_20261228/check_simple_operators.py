"""Finite independent checks of the band, derivative and charge identities."""
from math import comb, pi
import unittest

import numpy as np
from scipy.linalg import solve_sylvester


def comm(x, y, sign=1):
    return x@y-sign*(y@x)


def close(x, y):
    np.testing.assert_allclose(x, y, rtol=2e-11, atol=2e-10)


def sample():
    # A zero block and positive-energy blocks with timelike and null momenta.
    energies = np.array([0., 0.3, 1., 2.5, 5., 11., 26., 30., 40.])
    momenta = energies*np.array([0., 1., -1., .7, -.3, .5, 0., -.9, .2])
    H = np.diag(np.repeat(energies, 4))
    P = np.diag(np.repeat(momenta, 4))
    f = np.array([[0., 1.], [0., 0.]])
    r = np.diag([1., -1.])
    parity = np.kron(np.eye(len(energies)), np.kron(r, r))
    q = [np.kron(np.diag(np.sqrt(energies+momenta)), np.kron(f, np.eye(2))),
         np.kron(np.diag(np.sqrt(energies-momenta)), np.kron(r, f))]
    rng = np.random.default_rng(1729)
    V = rng.normal(size=H.shape) + 1j*rng.normal(size=H.shape)
    return H, P, parity, q, V


class TestEnergy(unittest.TestCase):
    def test_fourier(self):
        # The product identity in section 3 for every jet of the cutoff.
        for p in range(22):
            for i in range(p+1):
                self.assertEqual(sum((-1)**l * comb(p, l)*comb(p-l, i-l)
                                     for l in range(i+1)), int(i == 0))
        # Integration of an actual smooth periodic cutoff on [-1,1].
        x = np.arange(512)/256-1
        f = (1+np.cos(pi*x))**8 * np.exp(0.11j*pi*np.sin(pi*x))
        spectrum = np.fft.fft(f)/len(x)
        for r in (0, 3, 9, 20):
            partial = sum(spectrum[k]*np.exp(1j*pi*k) for k in range(-r, r+1))
            if r == 20:
                close(partial, f[256])
            else:
                self.assertGreater(abs(partial-f[256]), 1e-6)

    def test_bands(self):
        H, _, _, _, V = sample()
        E = np.diag(H)
        cuts = np.floor(np.log2(1+E)).astype(int)
        ntested = 0
        for m in np.unique(cuts):
            for n in np.unique(cuts):
                if abs(m-n) < 2:
                    continue
                M, N = cuts == m, cuts == n
                A, B = np.diag(E[M]), np.diag(E[N])
                target = V[np.ix_(M, N)]
                Y = A@target-target@B
                X = solve_sylvester(A, -B, Y)
                close(X, target)
                R = 2**max(m, n)
                self.assertLessEqual(R*np.linalg.norm(X, 2), 2*np.linalg.norm(Y, 2))
                self.assertGreaterEqual(np.min(abs(E[M, None]-E[None, N])), R/2)
                ntested += 1
        self.assertGreater(ntested, 16)
        # For fixed max(m,n)=j, sum over the j lower bands on both
        # sides. At N=k+sigma+2 the geometric tail has a uniform bound.
        self.assertLess(sum((2*j+1)*4.**(-j) for j in range(500)), 2.23)
        print(ntested, "separated spectral blocks")

    def test_charge_and_time(self):
        H, P, parity, q, V = sample()
        E, p = np.diag(H), np.diag(P)
        for a in range(2):
            for b in range(2):
                close(comm(q[a], q[b], -1), 0)
                close(comm(q[a], q[b].T, -1), (H+(-1)**a*P) if a == b else 0)
            close(comm(q[a], H), 0)
            close(comm(q[a], P), 0)
        for sign in (1, -1):
            F = (V+sign*(parity@V@parity))/2
            for A in (np.diag(np.exp(-.25*E)), np.diag(np.exp(1j*(.7*E-.13*p)))):
                for a in range(2):
                    X = A@F@A.conj().T
                    Q, B = q[a], q[a].T
                    close(comm(Q, X, sign), A@comm(Q, F, sign)@A.conj().T)
                    Y = comm(Q, comm(B, X, sign), -sign)+comm(B, comm(Q, X, sign), -sign)
                    close(Y, comm(H+(-1)**a*P, X))
                    self.assertGreater(np.linalg.norm(comm(Q, X, -sign)-comm(Q, X, sign)), 1)
            Eij = E[:, None]-E[None, :]
            real_deriv = 1j*Eij*F
            euclid_deriv = -comm(H, F)
            close(1j*real_deriv, euclid_deriv)
            # Gaussian convention: Wick rotation t -> i s.
            dt = 1.e-6
            difference = (np.exp(-dt*Eij)-np.exp(dt*Eij))*F/(2*dt)
            self.assertLess(np.linalg.norm(difference-euclid_deriv),
                            5.e-10*np.linalg.norm(euclid_deriv))


if __name__ == "__main__":
    unittest.main()
