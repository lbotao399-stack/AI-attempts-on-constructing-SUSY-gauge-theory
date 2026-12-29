"""Diagnostics for faces.md. Spin and SU(2) conventions from #1592."""
import os

for key in ("OMP_NUM_THREADS", "MKL_NUM_THREADS", "OPENBLAS_NUM_THREADS"):
    os.environ[key] = "1"

from itertools import combinations, product
import numpy as np
from numpy.linalg import eigh, eigvalsh, norm

rng = np.random.default_rng(305_016_20261229)
sigma = np.array([[[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]])
I2, I3, I4 = (np.eye(n) for n in (2, 3, 4))
gamma = [np.kron(sigma[0], s) for s in sigma] + [np.kron(sigma[1], I2)]
planes = list(combinations(range(4), 2))
checks = 0
count = 0
chord = 0.
seams = 0
tol = 6e-10


def same(a, b):
    global checks
    np.testing.assert_allclose(a, b, rtol=tol, atol=tol)
    checks += 1


def positive(a):
    global checks
    same(a, a.conj().T)
    low = eigvalsh(a)[0]
    if low < -tol:
        raise ArithmeticError(low)
    checks += 1


def su2(v):
    t = norm(v)
    return np.cos(t)*I2 + 1j*np.sinc(t/np.pi)*np.einsum("k,kij->ij", v, sigma)


def adj(u):
    return np.einsum("aij,bji->ab", sigma, u @ sigma @ u.conj().T).real/2


def vector(u):
    return np.einsum("aij,ji->a", sigma, u).imag/2


def bracket(v):
    h = 0.5j*np.einsum("a,aij->ij", v, sigma)
    return np.einsum("aij,bji->ab", sigma, h @ sigma - sigma @ h).real/2


def spectral(h, f):
    a, u = eigh(h)
    return (u * f(a)) @ u.conj().T


def rows():
    m, n = [], []
    for i, j in planes:
        for s, t in product((-1, 1), repeat=2):
            # Euclidean input coordinates after absorbing sqrt(1/4).
            m.append(gamma[i] @ gamma[j] / 2)
            n.append((t*gamma[i] - s*gamma[j])/2)
    m, n = np.hstack(m), np.hstack(n)
    same(m @ m.conj().T, 6*I4)
    same(n @ n.conj().T, 12*I4)
    same(m @ n.conj().T, 0)
    same(norm(np.vstack([np.sqrt(2)*m, n]), 2)**2, 12)
    same(norm(m-n, 2)**2, 18)


def lattice(shape, spin, amplitude, change):
    global count, chord, seams
    sites = list(product(*(range(n) for n in shape)))
    index = {x: i for i, x in enumerate(sites)}
    size = len(sites)

    def step(x, i, sign):
        y = list(sites[x])
        y[i] += sign
        seam = 1 if y[i] in range(shape[i]) else spin[i]
        y[i] %= shape[i]
        return index[tuple(y)], seam

    gauge = [su2(v * change) for v in rng.normal(size=(size, 3))]
    links = np.empty((size, 4, 2, 2), complex)
    shifts = []
    for i in range(4):
        z = np.zeros((size*3, size*3))
        for x in range(size):
            y, phase = step(x, i, 1)
            v = rng.normal(size=3)
            if amplitude < 0:
                # One exact full-collar link, no small-angle linearization.
                raw = su2((-amplitude if x == i == 0 else 0)*v/norm(v))
            else:
                raw = su2(amplitude*v/norm(v))
            u = gauge[x] @ raw @ gauge[y].conj().T
            links[x, i] = u
            z[3*x:3*x+3, 3*y:3*y+3] = phase*adj(u)
        same(z @ z.T, np.eye(3*size))
        shifts.append(z)

    # Build the Wilson and half-overlap matrices independently from shifts.
    eye = np.eye(size*3)
    Ls = [eye-(z+z.T)/2 for z in shifts]
    ds = [(z-z.T)/2 for z in shifts]
    L = np.kron(I4, sum(Ls))
    A = sum(np.kron(g, d) for g, d in zip(gamma, ds, strict=True))
    I = np.eye(12*size)
    H = L-I+A
    S2 = H.conj().T @ H
    S = spectral(S2, np.sqrt)
    D = (I + H @ spectral(S2, lambda a: 1/np.sqrt(a))) / 2
    same(S @ S, S2)
    same(D.conj().T @ D, (D+D.conj().T)/2)
    shape_all = (12*size,)*2
    Q, F, C, P, Fbar = (np.zeros(shape_all, complex) for _ in range(5))
    B = np.zeros(size)
    G = np.zeros((size, 6, 3))

    for x in range(size):
        for ij, (i, j) in enumerate(planes):
            count += 1
            corners, edges, fermion = [], [], []
            y = x
            for mu, sign in [(i, 1), (j, 1), (i, -1), (j, -1)]:
                dest, seam = step(y, mu, sign)
                corners.append(y)
                edges.append(links[y, mu] if sign > 0 else links[dest, mu].conj().T)
                fermion.append(seam)
                y = dest
            same(y, x)
            same(np.prod(fermion), 1)
            seams += int(-1 in fermion)
            u = np.linalg.multi_dot(edges)
            r = norm(I2-u, 2)
            if r > 1/120+1e-12:
                raise ArithmeticError(r)
            chord = max(chord, r)
            v = vector(u)
            theta = np.arctan2(norm(v), u.trace().real/2)
            R = adj(su2(v*theta/(4*norm(v))) if norm(v) > 0 else I2)
            J = R @ R - R.T @ R.T
            same(np.linalg.matrix_power(R, 4), adj(u))
            d = norm(I3-adj(u), 2)
            same(norm(J, 2), d)
            same(J, bracket(2*v))
            # A_a sends the site frame to the uniform-edge face frame.
            basis = [I3]
            for sgn, edge in zip(fermion, edges, strict=True):
                basis.append(R.T @ basis[-1] @ (sgn*adj(edge)))
            same(basis.pop(), I3)
            Z = np.zeros((12, 12))
            T = np.zeros((12, 12))
            J2 = np.zeros((12, 12))
            J0 = np.zeros((12, 12))
            for a, y in enumerate(corners):
                aa = slice(3*a, 3*a+3)
                b = (a+1) % 4
                c = (a+2) % 4
                Z[aa, 3*b:3*b+3] = R
                T[aa, aa] = basis[a]
                J2[aa, 3*c:3*c+3] = J/4
                J0[aa, aa] = J/4
                B[y] += d*d/4
                loop = np.linalg.multi_dot(edges[a:]+edges[:a])
                G[y, ij] += vector(loop)/2
                same(basis[a].T @ J @ basis[a], bracket(2*vector(loop)))

            cos = (Z+Z.T)/2
            q = cos @ cos - cos
            p = spectral(q, lambda a: np.maximum(0, -a))
            positive(.0021*(2*np.eye(12)-2*cos) + .0315*d*d*np.eye(12) - p)
            positive(np.eye(12)/240-p)
            loc = np.array([3*y+k for y in corners for k in range(3)])
            all_indices = np.hstack([loc+k*3*size for k in range(4)])
            pos = np.ix_(all_indices, all_indices)
            Q[pos] += np.kron(I4, T.T @ q @ T)
            P[pos] += np.kron(I4, T.T @ p @ T)
            F[pos] += np.kron(gamma[i] @ gamma[j], T.T @ J2 @ T)
            Fbar[pos] += np.kron(gamma[i] @ gamma[j], T.T @ J0 @ T)
            sign_i = np.repeat([1, -1, -1, 1], 3)
            sign_j = np.repeat([1, 1, -1, -1], 3)
            C[pos] += (np.kron(gamma[i], T.T @ (sign_j[:, None]*J2) @ T)
                       - np.kron(gamma[j], T.T @ (sign_i[:, None]*J2) @ T))

    same(Q, np.kron(I4, sum(Ls[i] @ Ls[j] + Ls[j] @ Ls[i] for i, j in planes)))
    same(C, L @ A - A @ L)
    same(F, sum(np.kron(gamma[i] @ gamma[j], ds[i] @ ds[j] - ds[j] @ ds[i])
                for i, j in planes))
    same(S2, I+Q-F+C)
    for obj in (Q, F, C, P, Fbar):
        same(obj, obj.conj().T)
    W = np.diag(np.tile(np.repeat(B, 3), 4))
    positive(.0126*2*L+.126*W-P)
    positive(.1*I-P)
    positive(Q+P)
    for sign in [-1, 1]:
        positive(.0252*2*L + sign*(F-Fbar))
    positive(12*W - 2*(F @ F) - C @ C)
    positive(18*W - (F-C) @ (F-C))
    X = P+F-C
    positive(.274*I - X)
    positive(.274*I + X)
    positive(X + .293*(X @ X) - 2*(I-S))
    dual = np.array([1, -1, 1, 1, -1, 1])[None, :, None]*G[:, ::-1, :]
    Dsquare = D.conj().T @ D
    for k, sign in enumerate([1, -1]):
        phi = norm((G+sign*dual)/2, axis=(1, 2))
        cut = slice(6*size*k, 6*size*(k+1))
        potential = np.diag(np.tile(np.repeat(np.sqrt(8/3)*phi, 3), 2))
        positive(potential - Fbar[cut, cut])
        positive(potential + (28*Dsquare + 3.65*W - .961*2*L)[cut, cut])
        positive((.2*P + 12*W - X @ X)[cut, cut])


if __name__ == "__main__":
    rows()
    full = -2*np.arcsin(1/240)
    for signs in [(-1, -1, -1, -1), (1, 1, 1, -1)]:
        for amplitude in [0, .0018, full]:
            lattice((2, 2, 2, 2), signs, amplitude, 1.3)
    lattice((3, 3, 3, 3), (-1, -1, -1, -1), .002, 1.1)
    same(chord, 1/120)
    print(f"PASS {count} squares, {seams} crossing spin seams,"
          f" {checks} comparisons, maximum chord {chord:.12g}")
