"""Finite checks for the compact scalar insertion. Run with python3 -I -B."""
from fractions import Fraction
from itertools import product
from math import exp, sqrt
import numpy as np
import sympy as sp


def spectral_check():
    """Center before splitting. Include full degenerate blocks with half weight."""
    S = sp.Rational
    eigs = [S(1), S(1), S(1, 2), S(1, 8)]
    transfer = sp.diag(*eigs)
    numerator = sp.diag(0, 0, 0, 1)
    h_mid = sp.Matrix([[1, 1, 1, 0], [1, -2, 0, 1], [1, 0, 0, 1], [0, 1, 1, 3]])
    rot = sp.eye(4)
    t = S(1, 16)
    rot[0, 0] = rot[3, 3] = (1 - t*t)/(1 + t*t)
    rot[0, 3] = -2*t/(1+t*t)
    rot[3, 0] = -rot[0, 3]
    assert rot.T*rot == sp.eye(4)
    hard = rot.T*h_mid*rot
    full = hard + rot.T*numerator*rot
    n = 12
    rho = transfer**n / sp.trace(transfer**n)
    prob = sp.trace(rho*rot.T*numerator*rot)
    assert 0 < prob < S(1, 100)

    def measure(o):
        oc = o - sp.trace(rho*o)*sp.eye(4)
        measures = {}
        for i, li in enumerate(eigs):
            for j, lj in enumerate(eigs):
                if li < lj:
                    continue
                ratio = lj/li
                half = S(1, 2) if ratio == 1 else S(1)
                w = half*rho[i, i]*oc[i, j]**2
                measures[ratio] = measures.get(ratio, S(0)) + w
        return oc, measures

    fullc, f = measure(full)
    _, h = measure(hard)
    _, delta = measure(full-hard)
    assert sum(delta.values()) <= prob
    total_variation = sum(abs(f[r] - h[r]) for r in f)
    # Squared bound, using ||A||,||H|| <= 7, delta <= 1 on event.
    assert total_variation**2 <= 14**2 * prob
    for d in range(n+1):
        cyclic = sp.trace(transfer**(n-d)*fullc*transfer**d*fullc) / sp.trace(transfer**n)
        assert cyclic == sum((r**d + r**(n-d))*w for r, w in f.items())
    print("exact centered transfer: all 13 lags, full degeneracy atom, asymmetric pair weights and rare-event TV")


def fourier_check():
    """At 4^3 flat links the spectrum of the scalar W is rational."""
    axis = [0, 1, 2, 1]
    levels = [sum(axis[j] for j in ijk) for ijk in product(range(4), repeat=3)]
    # 6 one-particle modes per site and an 8-site box of unit source.
    tr_d = 6 * Fraction(8, 64) * sum(Fraction(1, 1+w) for w in levels)
    hard = 6 * Fraction(8, 64) * sum(Fraction(1, 1+w) for w in levels if w > 0)
    assert tr_d == Fraction(381, 28) and hard == Fraction(90, 7)
    assert tr_d-hard == Fraction(3, 4)
    print("exact 4^3 spatial Wilson trace: total 381/28, both-high 90/7, soft trace 3/4")


def covariant_heat_check():
    """Numerical native nearest-neighbor SU(2)-adjoint stencil; not a limit check."""
    n = 4
    fields = list(product(range(n), repeat=3))
    dim = 3*len(fields)
    rng = np.random.default_rng(301)
    w = 3*np.eye(dim)
    w0 = 3*np.eye(len(fields))
    for i, y in enumerate(fields):
        for mu in range(3):
            yp = list(y)
            yp[mu] = (yp[mu]+1)%n
            j = fields.index(tuple(yp))
            z = rng.normal(size=3)
            z /= np.linalg.norm(z)
            cross = np.array([[0, -z[2], z[1]], [z[2], 0, -z[0]], [-z[1], z[0], 0]])
            theta = rng.uniform(-.4, .4)
            r = np.eye(3)+np.sin(theta)*cross+(1-np.cos(theta))*cross@cross
            block_i = slice(3*i, 3*i+3)
            block_j = slice(3*j, 3*j+3)
            w[block_i, block_j] -= r/2
            w[block_j, block_i] -= r.T/2
            w0[i, j] -= .5
            w0[j, i] -= .5
    eig, vec = np.linalg.eigh(w)
    e0, v0 = np.linalg.eigh(w0)
    ak = .9
    t = ak**-2
    k = (vec*np.exp(-t*eig/2))@vec.T
    k0 = (v0*np.exp(-t*e0/2))@v0.T
    mask = eig <= ak**2
    p = vec[:, mask] @ vec[:, mask].T
    pet = (vec[:, mask]*np.exp(t*eig[mask]))@vec[:, mask].T
    f = np.diag(np.repeat([(-1)**sum(y) if max(y) < 2 else 0 for y in fields], 3))
    weight = np.repeat([exp(-sum(min(u, n-u) for u in y)/sqrt(t)) for y in fields], 3)
    left, right = k*weight, (k@f)/weight[:, None]
    err = np.max(abs(p@f - pet@left@right))
    assert err < 3e-13
    lhs = np.linalg.svd(p@f, compute_uv=False).sum()
    bound = np.exp(1)*np.linalg.norm(left, "fro")*np.linalg.norm(right, "fro")
    assert lhs <= bound
    blocks = k.reshape(len(fields),3,len(fields),3).transpose(0,2,1,3)
    blocknorms = np.linalg.svd(blocks, compute_uv=False)[:,:,0]
    assert np.max(blocknorms-k0) < 5e-13
    print(f"native nonflat 4^3: {mask.sum()} soft color modes, {len(fields)**2} heat blocks,"
          f" one-leg S1={lhs:.10f}, factored bound={bound:.10f}, max identity error={err:.2g}")


if __name__ == "__main__":
    spectral_check()
    fourier_check()
    covariant_heat_check()
