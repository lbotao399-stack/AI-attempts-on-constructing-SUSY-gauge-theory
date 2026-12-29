#!/usr/bin/env python3
"""Finite diagnostics for the localized overlap and energy estimates."""
import os

for key in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"

from itertools import combinations, product
from math import sqrt

import numpy as np
from numpy.linalg import eigh, eigvalsh, norm

rng = np.random.default_rng(305_1229)
sigma = np.array([[[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]])
I2, I3, I4 = (np.eye(n) for n in (2, 3, 4))
gamma = [np.kron(sigma[0], s) for s in sigma] + [np.kron(sigma[1], I2)]
chir = np.kron(sigma[2], I2)
pairs = list(combinations(range(4), 2))
checked = 0


def same(x, y, tol=2e-11):
    global checked
    np.testing.assert_allclose(x, y, rtol=tol, atol=tol)
    checked += 1


def su2(v):
    t = norm(v)
    return np.cos(t) * I2 + 1j * np.sinc(t / np.pi) * np.einsum("k,kij->ij", v, sigma)


def adj(u):
    return np.einsum("aij,bji->ab", sigma, u @ sigma @ u.conj().T).real / 2


def algebra(v):
    a = 0.5j * np.einsum("k,kij->ij", v, sigma)
    return np.einsum("aij,bji->ab", sigma, a @ sigma - sigma @ a).real / 2


def star(f):
    # lexicographic 12,13,14,23,24,34
    return f[::-1] * np.array([1, -1, 1, 1, -1, 1])[:, None]


def curvature(f):
    return sum(np.kron(gamma[i] @ gamma[j], algebra(v))
               for (i, j), v in zip(pairs, f, strict=True))


def check_spin():
    for i, j in product(range(4), repeat=2):
        same(gamma[i] @ gamma[j] + gamma[j] @ gamma[i], 2 * (i == j) * I4)
    c = np.hstack(gamma)
    project = np.eye(16) - c.conj().T @ c / 4
    same(c @ project, 0)
    same(project @ project, project)
    for _ in range(192):
        f = rng.normal(size=(6, 3))
        f[rng.integers(6)] = 0
        plus, minus = ((f + sign * star(f)) / 2 for sign in (1, -1))
        same(norm(plus)**2 + norm(minus)**2, norm(f)**2)
        cp, cm = curvature(plus), curvature(minus)
        same(cp @ cm, 0)
        same(curvature(f), cp + cm)
        for h, g in ((cp, plus), (cm, minus)):
            same(h.conj().T, h)
            assert min(norm(h[:6]), norm(h[6:])) < 1e-11
            assert np.max(np.abs(eigvalsh(h))) <= sqrt(3) * norm(g) + 1e-11
        n = rng.normal(size=4)
        n /= norm(n)
        v = rng.normal(size=4) + 1j * rng.normal(size=4)
        same(norm(project @ np.kron(n, v))**2, 0.75 * norm(v)**2)
    # For B = identity the coupling has eigenvalue of magnitude four.
    f = np.vstack([I3, np.zeros((3, 3))])
    for sign in (1, -1):
        form = f + sign * star(f)
        same(np.max(np.abs(eigvalsh(curvature(form)))), 4.0)
    # Verify chord and the signed first-order adjoint in noncommuting loops.
    for _ in range(128):
        x, y, z, t = (su2(a) for a in 1e-3 * rng.normal(size=(4, 3)))
        u = x @ y @ z.conj().T @ t.conj().T
        r = norm(u - I2, ord=2)
        v = np.einsum("aij,ji->a", sigma, u).imag / 2
        g = 2 * r * v / norm(v)
        same(g @ g, 8 * (1 - u.trace().real / 2))
        assert norm(adj(u) - I3 - algebra(g)) < 4 * r*r
        same(adj(u), adj(x) @ adj(y) @ adj(z).T @ adj(t).T)
    # Actual 4d bubble radial integrals divided by 2 pi^2.
    from fractions import Fraction as Q
    mass4, energy = Q(1, 12), Q(2, 3)
    assert (2 * energy)**2 / (2 * mass4) == Q(64, 6)
    assert Q(64, 6) * Q(16, 9) / 3 == Q(512, 81)


def lattice(n, cartan):
    sites = list(product(range(n), repeat=4))
    size = len(sites)
    table = {x: i for i, x in enumerate(sites)}
    links = np.empty((size, 4, 2, 2), dtype=complex)
    for x in range(size):
        for mu in range(4):
            v = ([0, 0, np.pi / (2*n)] if cartan else 2e-4 * rng.normal(size=3))
            links[x, mu] = su2(v)

    def move(x, mu, s=1):
        y = list(sites[x])
        y[mu] += s
        spin = -1 if y[mu] not in range(n) else 1
        y[mu] %= n
        return table[tuple(y)], spin

    def path(x, letters):
        u, spin = I2, 1
        for mu, step in letters:
            y, h = move(x, mu, step)
            u = u @ (links[x, mu] if step == 1 else links[y, mu].conj().T)
            spin *= h
            x = y
        return x, u, spin

    shifts = []
    for mu in range(4):
        m = np.zeros((3*size, 3*size))
        for x in range(size):
            y, h = move(x, mu)
            m[3*x:3*x+3, 3*y:3*y+3] = h * adj(links[x, mu])
        same(m.T @ m, np.eye(3*size))
        shifts.append(m)
    for i, j in pairs:
        for x in range(size):
            face = [(i, 1), (j, 1), (i, -1), (j, -1)]
            end, plaquette, seam = path(x, face)
            assert (end, seam) == (x, 1)
            assert norm(plaquette-I2, ord=2) < 1 / 120
            for s, t in product((1, -1), repeat=2):
                # Move the base point by the positive boundary to the corner.
                arc = [(i, 1)] * (s < 0) + [(j, 1)] * (t < 0)
                y, a, _ = path(x, arc)
                z, b, h = path(y, [(i, s), (j, t)])
                z2, c, h2 = path(y, [(j, t), (i, s)])
                assert (z, h) == (z2, h2)
                loop = a @ b @ c.conj().T @ a.conj().T
                same(loop, plaquette if s*t == 1 else plaquette.conj().T)
    eye = np.eye(3*size)
    delta = [(t - t.T) / 2 for t in shifts]
    inc = [t - eye for t in shifts]
    big = np.eye(12*size)
    herm = np.kron(chir, eye)
    diff = sum(np.kron(g, b) for g, b in zip(gamma, delta, strict=True))
    kin = sum(b.T @ b for b in inc)
    h0 = np.kron(I4, kin / 2 - eye) + diff
    hh = herm @ h0
    same(hh, hh.conj().T)
    values, vectors = eigh(hh)
    assert min(abs(values)) >= sqrt(0.5)
    overlap = (big + herm @ ((vectors * np.sign(values)) @ vectors.conj().T)) / 2
    positive = overlap.conj().T @ overlap
    same((overlap + overlap.conj().T) / 2, positive)
    same(herm @ positive, positive @ herm)
    square = sum(np.kron(I4, b.T @ b) for b in delta)
    mixed = sum(np.kron(gamma[i] @ gamma[j], delta[i] @ delta[j] - delta[j] @ delta[i])
                for i, j in pairs)
    same(diff.conj().T @ diff, square - mixed)
    same(square, np.kron(I4, kin - sum((z @ z).T @ (z @ z) for z in inc) / 4))
    if not cartan:
        assert norm(mixed) > 1e-4
    vals = eigvalsh(positive)
    rank0 = (vals < 1e-11).sum()
    if cartan:
        assert rank0 == 8
    else:
        assert rank0 == 0
    print(f"n={n} Cartan={cartan}  kernel={rank0}  min Wilson={min(abs(values)):.6f}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    check_spin()
    for side in (2, 3):
        for abelian in (False, True):
            lattice(side, abelian)
    print(f"Passed {checked} numerical comparisons and all structural assertions")
    print("Finite matrices only. No asymptotic or gauge integral verified.")
