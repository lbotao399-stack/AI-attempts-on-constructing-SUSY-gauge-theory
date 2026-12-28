"""Momentum-space Hessians, SUSY and current of higgs_charges.md.

This is a finite-dimensional evaluator, with site momentum suppressed. Color
precedes spin here. Bosons are ordered by link direction then color, followed
by sqrt(2) times real and imaginary scalar fluctuations. Ordered dot products
of the complex-linear supersymmetry variations use transpose.
"""
from itertools import combinations
from pathlib import Path
from runpy import run_path

import numpy as np

op = run_path(str(Path(__file__).with_name("overlap.py")))
c, chir = op["C"], op["CHI"]
gamma = np.array(op["GAMMA"])
unit = np.eye(4)
signs = (1, -1)
proj = {s: (unit+s*chir)/2 for s in signs}
b = {s: -1j*s*np.sqrt(2) for s in signs}
planes = tuple(combinations(range(4), 2))
wedges = np.array([gamma[i]@gamma[j] for i, j in planes])


def slash(p):
    return np.einsum("i,ijk->jk", p, gamma)


def repeated_quarks(colors, flavors):
    t = (np.array([[[0., 1.], [-1., 0.]]])/np.sqrt(2) if colors == 1
         else op["realify"](op["su_generators"](colors)))
    return np.array([np.kron(np.eye(flavors), g) for g in t])


def dflat(colors, flavors, seed=314159):
    """A sample fully broken paired background, complex even in the real basis."""
    rng = np.random.default_rng(seed)
    q = (rng.normal(size=(flavors, 2*colors))
         * np.exp(1j*rng.uniform(0., 2*np.pi, size=(flavors, 1))))
    return repeated_quarks(colors, flavors), q.ravel()


class Vacuum:
    """Any real skew representation on a regular D-flat background."""
    def __init__(self, generators, q, tol=2.e-10):
        t = np.asarray(generators)
        self.t, self.q = t, np.asarray(q)
        self.d, self.n = d, n = t.shape[:2]
        if (t.shape != (d, n, n) or self.q.shape != (n,) or np.iscomplexobj(t)
                or not np.allclose(t+t.transpose(0, 2, 1), 0, atol=tol)
                or not np.allclose(self.q.conj()@(t@self.q).T, 0, atol=tol)):
            raise ValueError("expected real skew generators with a D-flat vector")
        tq = t@self.q
        self.j = np.sqrt(2)*np.stack((tq.real, tq.imag), axis=1).reshape(d, 2*n).T
        self.h = np.sqrt(2)*np.stack((-tq.imag, tq.real), axis=1).reshape(d, 2*n).T
        self.mass2 = self.j.T@self.j
        if min(np.linalg.eigvalsh(self.mass2)) <= tol:
            raise ValueError("expected a regular vector")
        y = np.einsum("i,aij->aj", self.q.conj(), 1j*t)
        self.mass = np.sqrt(2)*np.block([[np.zeros((d, d)), y], [y.T, np.zeros((n, n))]])
        self.nb, self.nf = 4*d+2*n, 4*(n+d)
        self.link, self.scalar = np.split(np.eye(self.nb), [4*d], axis=0)
        self.chi, self.xi = np.split(np.eye(self.nf), [4*d], axis=0)
        self.link = self.link.reshape(4, d, -1)
        self.chi, self.xi = self.chi.reshape(d, 4, -1), self.xi.reshape(n, 4, -1)
        self.complex = {s: np.hstack((np.eye(n), 1j*s*np.eye(n)))/np.sqrt(2) for s in signs}

    def slots(self, p):
        der = 1j*np.asarray(p)
        f = np.array([der[i]*self.link[j]-der[j]*self.link[i] for i, j in planes])
        x = der[:, None, None]*self.scalar+self.j@self.link
        return f, x, self.h.T@self.scalar

    def boson(self, p):
        obs = np.vstack([f.reshape(-1, self.nb) for f in self.slots(p)])
        return obs.conj().T@obs

    def spin(self, p):
        return (np.kron(np.eye(self.d+self.n), 1j*c@slash(p))
                + np.kron(self.mass, op["CP"])+np.kron(self.mass.conj(), op["CM"]))

    def gauge(self, p):
        return np.vstack((np.kron(-1j*np.asarray(p)[:, None], np.eye(self.d)), self.j))

    def susy(self, p, z):
        """Q boson = U spin, Q spin = V boson. Also return the BV spin Hessian."""
        f, x, moment = self.slots(p)
        ell = np.einsum("mi,aik->mak", (z@c)@gamma, self.chi)
        qu = {s: b[s]*np.einsum("i,aik->ak", z@c@proj[s], self.xi) for s in signs}
        qr = np.vstack((qu[1]+qu[-1], -1j*(qu[1]-qu[-1])))/np.sqrt(2)
        u = np.vstack([ell.reshape(-1, self.nf), qr])
        h = chir@z
        qchi = np.einsum("pi,pak->aik", wedges@z, f)-1j*np.einsum("i,ak->aik", h, moment)
        qxi = sum(b[s]*np.einsum("mi,mak->aik", proj[s]@gamma@z, self.complex[s]@x)
                  for s in signs)
        v = np.vstack((qchi.reshape(-1, self.nb), qxi.reshape(-1, self.nb)))
        cross = np.outer(proj[1]@z, proj[-1]@z)
        hh = np.zeros((self.nf, self.nf), complex)
        hh[:4*self.d, :4*self.d] = np.kron(np.eye(self.d), np.outer(h, h))
        hh[4*self.d:, 4*self.d:] = np.kron(np.eye(self.n), -2*(cross+cross.T))
        return u, v, hh

    def current(self, p, z):
        """j_nu in the order boson(p) then spin, including i Gamma D."""
        f, x, moment = self.slots(p)
        out = []
        for g in gamma:
            gauge = np.einsum("pak,pi,ail->kl", f, z@c@wedges@g, self.chi, optimize=True)
            extra = 1j*np.einsum("ak,i,ail->kl", moment, z@c@chir@g, self.chi, optimize=True)
            matter = sum(b[s]*np.einsum("mak,mi,ail->kl", self.complex[s]@x,
                         z@c@gamma@g@proj[-s], self.xi, optimize=True) for s in signs)
            out.append(gauge+extra+matter)
        return np.array(out)
