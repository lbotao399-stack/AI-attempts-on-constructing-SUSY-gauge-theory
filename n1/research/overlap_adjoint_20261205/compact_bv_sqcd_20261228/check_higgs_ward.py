"""Microscopic symbols in higgs_ward.md. The lattice defects need not vanish."""
import os
from pathlib import Path
from runpy import run_path
import unittest

os.environ["OPENBLAS_NUM_THREADS"] = "1"
import numpy as np

ref = run_path(str(Path(__file__).resolve().with_name("higgs.py")))
gamma, chir, c, eye = (ref[key] for key in ("gamma", "chir", "c", "unit"))
signs, planes = ref["signs"], ref["planes"]
proj, weights = ref["proj"], ref["b"]


def close(x, y, tol=1.e-10):
    np.testing.assert_allclose(x, y, rtol=tol, atol=tol)


class Lattice(ref["Vacuum"]):
    def __init__(self, colors, f, alpha=.03470809424462):
        super().__init__(*ref["dflat"](colors, f))
        self.alpha = alpha

    def bdata(self, p, a):
        grad = np.expm1(1j*a*p)/a
        av = (1+np.exp(-1j*a*p))/2
        f = np.array([grad[i]*self.link[j]-grad[j]*self.link[i] for i, j in planes])
        x = grad[:, None, None]*self.scalar+self.j@self.link
        d = self.h.T@self.scalar
        obs = np.vstack([y.reshape(-1, self.nb) for y in [f, x, d]])
        clover = np.array([av[i]*av[j] for i, j in planes])[:, None, None]*f
        return obs.conj().T@obs, clover, av[:, None, None]*x, d

    def spin_full(self, k, a):
        r = 2*np.sin(k*a/2)**2
        u, h = r.sum(), np.sin(k*a)
        w = np.sqrt(1+u*u-r@r)
        diff = (u*u-r@r)/(1+w)
        kinetic = ((diff+u)*eye+1j*ref["slash"](h))/(w*a)
        c_lift = np.kron(np.eye(self.n+self.d), c)
        block = np.kron(np.eye(self.n+self.d), c@kinetic)
        mass = self.spin(np.zeros(4))*(1+self.alpha*(2*u)**2)
        return np.block([[block+mass, mass], [mass, mass-2*c_lift/a]])

    def transformation(self, p, z, a):
        # p is the boson momentum and also the output momentum for Q of bosons.
        u, _, hh = self.susy(p, z)
        u[:4*self.d] *= np.repeat((1+np.exp(1j*a*p))/2, self.d)[:, None]
        _, clover, centered, moment = self.bdata(p, a)
        qchi = (np.einsum("pi,pak->aik", ref["wedges"]@z, clover)
                - 1j*np.einsum("i,ak->aik", chir@z, moment))
        qxi = sum(weights[s]*np.einsum("mi,mak->aik", proj[s]@gamma@z,
                                      self.complex[s]@centered) for s in signs)
        return u, np.vstack((qchi.reshape(-1, self.nb), qxi.reshape(-1, self.nb))), hh

    def translation(self, p, direction, a):
        _, clover, centered, _ = self.bdata(p, a)
        links = np.zeros_like(self.link, dtype=complex)
        for (i, j), f in zip(planes, clover, strict=True):
            links[j] += direction[i]*f
            links[i] -= direction[j]*f
        links *= ((1+np.exp(1j*a*p))/2)[:, None, None]
        scalar = np.einsum("m,mik->ik", direction, centered)
        return np.vstack((links.reshape(-1, self.nb), scalar))


class Ward(unittest.TestCase):
    def test_translation_trace(self):
        r = Lattice(1, 2)
        a = .17
        direction = np.array([.3, .7, -1.4, .6])
        total = 0j
        for j in np.ndindex((4,)*4):
            p = np.array(j)*(2*np.pi/(4*a))
            k = r.bdata(p, a)[0]
            w = np.linalg.eigh(k)
            pos = w.eigenvalues > 1.e-7
            if sum(j):
                self.assertEqual(sum(~pos), r.d)
            else:
                self.assertEqual(sum(~pos), 2*r.n-r.d)
            operator = r.translation(p, direction, a)
            close(operator@w.eigenvectors[:, ~pos], 0)
            trace = np.trace(w.eigenvectors[:, pos].conj().T@operator@w.eigenvectors[:, pos])
            close(trace, np.trace(operator))
            total += trace
        close(total, 0)

    def test_profiled_limit(self):
        rng = np.random.default_rng(49242)
        p, k = rng.normal(size=(2, 4))*.35
        z = np.array([.7, -.23, .56, .81])+1j*np.array([-.7, -.31, -.54, .41])
        vector = z@c@gamma@z
        for colors, f in [(1, 2), (2, 3), (3, 5)]:
            r = Lattice(colors, f)
            n = r.nf
            target = np.einsum("i,ijk->jk", -1j*(p+k), r.current(p, z))
            errors = []
            for a in (.2, .02, .002, .0002):
                left, w, h = r.transformation(p, z, a)
                um = r.transformation(-p, z, a)[0]
                km = r.bdata(-p, a)[0]
                sk = r.spin_full(k, a)
                inv = -np.linalg.inv(sk)
                close(sk[:n]@inv[:, :n], -np.eye(n))
                close(sk[:n]@inv[:, n:], 0)
                spin = -np.linalg.inv(r.spin(k))
                # Current derivative against a principal external spin contact.
                local = w.T@sk[:n]@inv[:, :n]-km@um@inv[:n, :n]
                # Corrected square against another principal spinor.
                ip = 1j*vector@np.sin(a*p)/a
                propagator = -np.linalg.inv(r.spin_full(p, a))[:n, :n]
                contact = (w@left+ip*np.eye(n))@propagator
                errors.append([np.linalg.norm(local-target@spin),
                               np.linalg.norm(contact-h), np.linalg.norm(inv[n:, :n])])
            errors = np.array(errors)
            self.assertTrue(np.all(errors[0] > .00001))
            self.assertTrue(np.all(errors[-1] < .002*errors[0]), errors)
            self.assertTrue(np.all(errors[-1] < .11*errors[-2]), errors)


if __name__ == "__main__":
    unittest.main()
