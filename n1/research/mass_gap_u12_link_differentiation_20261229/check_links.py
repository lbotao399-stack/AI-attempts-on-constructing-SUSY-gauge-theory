#!/usr/bin/env python3
"""Small genuine AP SU(2) backgrounds, independent of the Lean computation.

This numerical diagnostic tests the single-link derivative. No sampling
or separation claim is made. NumPy is the only extra dependency.
"""
from itertools import product, combinations
import os
for name in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[name] = "1"
import numpy as np


j = 1j
I2 = np.eye(2, dtype=complex)
axes = np.array([[[0, j], [j, 0]], [[0, 1], [-1, 0]], [[j, 0], [0, -j]]])
gamma = np.array([
    [[0, 0, 0, -j], [0, 0, -j, 0], [0, j, 0, 0], [j, 0, 0, 0]],
    [[0, 0, 0, -1], [0, 0, 1, 0], [0, 1, 0, 0], [-1, 0, 0, 0]],
    [[0, 0, -j, 0], [0, 0, 0, j], [j, 0, 0, 0], [0, -j, 0, 0]],
    [[0, 0, 1, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, 1, 0, 0]],
])
chir = np.diag([1, 1, -1, -1])
spinJ = np.array([[0, 1, 0, 0], [-1, 0, 0, 0], [0, 0, 0, 1], [0, 0, -1, 0]])
sites = tuple(product(range(2), repeat=4))
dirs = tuple(range(4))
index = {s: i for i, s in enumerate(sites)}
size = 12*len(sites)
Id = np.eye(size, dtype=complex)
G = np.kron(np.eye(len(sites)), np.kron(chir, np.eye(3)))
C = np.kron(np.eye(len(sites)), np.kron(-spinJ @ chir, np.eye(3)))
spin = tuple(np.kron(np.eye(len(sites)), np.kron(g, np.eye(3))) for g in gamma)
stats = {}
M = 240**2
cap = 2*np.arcsin(1/(2*240))


def check(tag, lhs, rhs, eps):
    absolute = np.max(np.abs(np.asarray(lhs)-np.asarray(rhs)))
    scale = max(1., np.max(np.abs(np.asarray(rhs))))
    d = float(absolute/scale)
    if not d <= eps:
        raise AssertionError((tag, d, eps))
    k, old = stats.get(tag, (0, 0.))
    stats[tag] = (k+1, max(d, old))


def rotor(a, t):
    return np.cos(t)*I2+np.sin(t)*a


def advance(s, mu):
    return s[:mu] + (1-s[mu],) + s[mu+1:]


def adjoint(u):
    return np.asarray(u).conj().T


def color(u, du):
    # Compare the lifted matrix with a direct trace, including the
    # conjugate link in the tangent.
    c = u @ axes @ adjoint(u)
    dc = du @ axes @ adjoint(u) + u @ axes @ adjoint(du)
    def read(z):
        return -0.5*np.einsum("aij,bji->ab", axes, z).real
    return read(c), read(dc)


def wilson(U, dU, validate=True):
    X = -Id.copy()
    Y = np.zeros_like(X)
    for mu in dirs:
        T, V = np.zeros_like(X), np.zeros_like(X)
        for s in sites:
            i, k = 12*index[s], 12*index[advance(s, mu)]
            A, dA = color(U[s, mu], dU[s, mu])
            sign = 1-2*s[mu]
            T[i:i+12, k:k+12] = sign*np.kron(np.eye(4), A)
            V[i:i+12, k:k+12] = sign*np.kron(np.eye(4), dA)
        if validate:
            check("seam/unitarity", adjoint(T) @ T, Id, 6e-14)
            check("transport tangent", adjoint(V) @ T + adjoint(T) @ V, 0., 6e-14)
        X += Id - (T+adjoint(T))/2 + spin[mu] @ ((T-adjoint(T))/2)
        Y += -(V+adjoint(V))/2 + spin[mu] @ ((V-adjoint(V))/2)
    H, B = G @ X, G @ Y
    check("Wilson self-adjoint", H, adjoint(H), 2e-14)
    check("Wilson tangent", B, adjoint(B), 2e-14)
    return H, B


def via_spectrum(H, B=None):
    e, v = np.linalg.eigh(H)
    if np.max(abs(1-e**2/256)) > 1023/1024:
        raise AssertionError("admission margin")
    P = (v * np.sign(e)) @ adjoint(v)
    D = (Id+G @ P)/2
    if B is None:
        return D
    # Equal eigenvalues are allowed. Only cross-sign blocks contribute.
    diff = 2*((e[:, None] < 0) != (e[None, :] < 0))/(abs(e[:, None])+abs(e[None, :]))
    dP = v @ ((adjoint(v) @ B @ v)*diff) @ adjoint(v)
    check("sign involution", P @ P, Id, 1e-13)
    check("sign tangent", P @ dP+dP @ P, 0., 1e-13)
    check("sign commutator", H @ dP-dP @ H, P @ B-B @ P, 1e-13)
    return D, G @ dP/2


def via_iteration(H, B):
    # Newton-Schulz iteration in the matrix algebra. No eigenvectors.
    x, y = H/16, B/16
    for _ in range(18):
        r = 3*Id-x @ x
        x, y = x @ r/2, (y @ r-x @ (x @ y+y @ x))/2
    return (Id+G @ x)/2, G @ y/2


def quadrature(order):
    z, w = np.polynomial.legendre.leggauss(order)
    phi = (z[:, None]+1)*cap/2
    q = 1-4*M*np.sin(phi/2)**2
    # Normalized Haar on S^3. t is the cosine of the angle between
    # the vector parts. Its conditional distribution is uniform.
    factor = (np.sin(phi)**2*np.exp(-1/q)*(cap/(2*np.pi))
              *w[:, None]*w[None, :])
    return phi, z[None, :], factor


def collar(theta, rule):
    p, z, weight = rule
    gap = theta-p
    q = 1-M*(4*np.sin(gap/2)**2 + 2*np.sin(theta)*np.sin(p)*(1-z))
    dq = -2*M*(np.sin(gap)+np.cos(theta)*np.sin(p)*(1-z))
    hit = q > 0
    w = weight[hit] * np.exp(-1/q[hit])
    b = w.sum()
    if b == 0:
        return 0., 0.
    return b, (w*dq[hit]/q[hit]**2).sum()/b


def plaquette(U, dU, s, mu, nu):
    word = ((s, mu), (advance(s, mu), nu), (advance(s, nu), mu), (s, nu))
    p, dp = I2.copy(), np.zeros_like(I2)
    for i, l in enumerate(word):
        v, dv = U[l], dU[l]
        if i >= 2:
            v, dv = adjoint(v), adjoint(dv)
        p, dp = p @ v, dp @ v+p @ dv
    return p, dp


def angle(p, dp):
    # Stable near identity. The class function has derivative zero
    # at the identity, including nonzero tangents there.
    h = np.linalg.norm(p-I2)/np.sqrt(2.)
    if h < 1e-14:
        return 0., 0.
    return 2*np.arcsin(h/2), np.vdot(p-I2, dp).real/(2*h*np.sqrt(1-h*h/4))


def edited(U, key, a, t):
    A = U.copy()
    A[key] = rotor(a, t) @ U[key]
    return A


def d4(f, h):
    return (8*(f(h)-f(-h))-(f(2*h)-f(-2*h)))/(12*h)


def gauge(U, dU, key, a):
    coarse, fine = quadrature(112), quadrature(176)
    beta = 37.
    action = 0.
    for s in sites:
        for mu, nu in combinations(dirs, 2):
            p, dp = plaquette(U, dU, s, mu, nu)
            t, dt = angle(p, dp)
            if t >= cap:
                raise AssertionError("outside inner cap")
            if not dp.any():
                continue
            b, db = collar(t, fine)
            c, dc = collar(t, coarse)
            check("collar value refinement", c/b, 1., 1e-10)
            check("collar log-slope refinement", dc, db, 3e-8)
            tang = beta*np.trace(dp).real/2 + db*dt
            def piece(e):
                P = plaquette(edited(U, key, a, e), dU, s, mu, nu)[0]
                th = angle(P, dp)[0]
                # Subtract the baseline for a stable difference of logs.
                return (beta*np.trace(P-p).real/2
                        + np.log(collar(th, fine)[0]/b))
            check("plaquette log-density", tang, d4(piece, 2e-6), 2e-7)
            action += tang
    return action


def run():
    rng = np.random.default_rng(490312)
    check("charge square", C @ C, -Id, 0.)
    for i in dirs:
        for k in dirs:
            check("Clifford", gamma[i] @ gamma[k]+gamma[k] @ gamma[i],
                  2*int(i == k)*np.eye(4), 0.)
    for a in axes:
        for t in (-2., -0.1, 0., 1., 3.):
            g = rotor(a, t)
            check("SU2 det", np.linalg.det(g), 1., 5e-15)
            check("SU2 path", g @ rotor(a, 0.3), rotor(a, t+0.3), 6e-15)
            check("SU2 tangent", a @ g, d4(lambda h: rotor(a, t+h), 1e-4), 1e-10)
    for u in (2.02, 2.75, 3.5):
        check("dead collar", np.array(collar(u*cap, quadrature(96))), np.zeros(2), 0.)
    survived = 0
    for trial in range(4):
        U = {}
        for s in sites:
            for mu in dirs:
                v = rng.normal(size=3)
                omega = np.tensordot(v/np.linalg.norm(v), axes, axes=1)
                U[s, mu] = rotor(omega, rng.uniform(-0.0007, 0.0007) if trial else 0.)
        key = sites[5*trial], trial
        a = axes[trial % 3]
        dU = {l: np.zeros_like(I2) for l in U}
        dU[key] = a @ U[key]
        force = gauge(U, dU, key, a)
        survived += int(abs(force) > 1e-7)
        H, B = wilson(U, dU)
        D, dD = via_spectrum(H, B)
        Z, dZ = via_iteration(H, B)
        check("overlap iteration", D, Z, 8e-14)
        check("tangent iteration", dD, dZ, 8e-14)
        check("overlap finite difference", dD,
              d4(lambda t: via_spectrum(wilson(edited(U, key, a, t), dU, validate=False)[0]), 0.00025), 1e-10)
        for m in (0., 0.0078125, 0.375, 1.):
            W = m*Id+(1-m)*D
            A = C @ W
            dW = (1-m)*dD
            dA = C @ dW
            check("Majorana skew", A, -A.T, 6e-14)
            check("Majorana tangent", dA, -dA.T, 6e-14)
            check("contact skew", dW @ (-C), -(dW @ (-C)).T, 6e-14)
            # This log test only uses the nonsingular numerical backgrounds.
            rate = np.trace(np.linalg.solve(A, dA))/2
            check("Majorana log-slope", rate,
                  d4(lambda h: np.linalg.slogdet(A+h*dA)[1]/2, 0.00035), 1e-9)
            if m == 1:
                check("constant mass endpoint", dA, 0., 0.)
        if trial:
            # Reversing one derivative sign should not pass this diagnostic.
            if np.max(np.abs(dD+dZ)) < 0.001:
                raise AssertionError("insensitive to wrong sign")
    if survived != 3:
        raise AssertionError("insufficient gauge signal")
    print("PASS", sum(n for n, _ in stats.values()), "numerical checks on four 2^4 lattices")
    for tag, (count, err) in stats.items():
        print(f"{tag:32s} {count:3d} max scaled error {err:.4g}")


if __name__ == "__main__":
    run()
