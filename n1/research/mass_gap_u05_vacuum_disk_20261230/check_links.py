"""Finite SU(2) checks on actual AP links. No gauge integration or sampling.

Conventions follow check_interface.py and check_chiral.py at 43d77c874.
Here the AP shifts are assembled by individual color columns, the sign is
taken by dense diagonalization and the polynomial by mode multiplication.
"""

import os
for name in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[name] = "1"

from itertools import product
import numpy as np


def require(ok, msg):
    if not ok:
        raise SystemExit("FAIL " + str(msg))


def close(a, b, msg, tol=4e-10):
    require(np.max(np.abs(a-b)) <= tol*max(1., np.max(np.abs(b))), msg)


N = 2
V = N**4
SITES = tuple(product(range(N), repeat=4))
P = np.array([[[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]])
GAMMA = [np.kron(P[1], q) for q in P] + [np.kron(P[0], np.eye(2))]
CHI = np.kron(P[2], np.eye(2))
C = np.kron(np.eye(V), np.kron(np.kron(-P[2], 1j*P[1]), np.eye(3)))
G = np.kron(np.eye(V), np.kron(CHI, np.eye(3)))
E = np.eye(12*V)


def pf(a):
    """Skew elimination with row and column pivoting in a fixed orientation."""
    a = a.copy()
    r = 1+0j
    for k in range(0, len(a), 2):
        j = k+1+int(np.argmax(np.abs(a[k, k+1:])))
        if j != k+1:
            a[[k+1, j]] = a[[j, k+1]]
            a[:, [k+1, j]] = a[:, [j, k+1]]
            r = -r
        b = a[k, k+1]
        if not b:
            return 0j
        r *= b
        w = np.outer(a[k, k+2:], a[k+1, k+2:])
        a[k+2:, k+2:] -= (w-w.T)/b
    return r


def links(case):
    rng = np.random.default_rng(19384+case)
    minus = np.diag(np.exp(1j*np.array([1., -1.])*np.pi/(2*N)))
    u = {}
    for x in SITES:
        for mu in range(4):
            direction = rng.normal(size=3)
            direction /= np.linalg.norm(direction)
            z = np.einsum("a,aij->ij", direction, P)
            t = (0., 0., .00061, .00088, .00072)[case]
            background = minus if case in (1, 3) else np.eye(2)
            u[x, mu] = background @ (np.cos(t)*np.eye(2) + 1j*np.sin(t)*z)
    return u


def advance(x, mu):
    return tuple((v+(mu == j)) % N for j, v in enumerate(x))


def operator(u, seam=True):
    for x, mu, nu in product(SITES, range(4), range(4)):
        if mu >= nu:
            continue
        loop = (u[x, mu] @ u[advance(x, mu), nu]
                @ u[advance(x, nu), mu].conj().T @ u[x, nu].conj().T)
        require(240**2*(2-np.trace(loop).real) < 1, "strict collar at the identity")
    w = 3*E.astype(complex)
    for mu, gamma in enumerate(GAMMA):
        for i, x in enumerate(SITES):
            j = SITES.index(advance(x, mu))
            a = u[x, mu]
            close(a.conj().T @ a, np.eye(2), "unitary links")
            close(np.linalg.det(a), 1., "unimodular links")
            t = np.column_stack([[np.trace(b @ a @ q @ a.conj().T).real/2
                                  for b in P] for q in P])
            close(t.T @ t, np.eye(3), "adjoint colors")
            s = -1 if seam and x[mu] == N-1 else 1
            ix, jx = slice(i*12, (i+1)*12), slice(j*12, (j+1)*12)
            w[ix, jx] += s*np.kron(gamma-np.eye(4), t)/2
            w[jx, ix] -= s*np.kron(gamma+np.eye(4), t.T)/2
    h = G @ w
    close(h, h.conj().T, "Wilson Hermiticity")
    val, v = np.linalg.eigh(h)
    require(.5 < min(abs(val)) and max(abs(val)) < 7.5, "sign window")
    d = (E+G @ ((v*np.sign(val)) @ v.conj().T))/2
    close((C @ d).T, -C @ d, "skewness")
    close((d+d.conj().T)/2, d.conj().T @ d, "GW circle")
    return d


def check(d, case):
    p = len(d)//2
    z = np.linalg.eigvalsh(d.conj().T @ d)
    require(z[0] > -1e-12 and z[-1] < 1+1e-12, "unit interval")
    packets = z.reshape(-1, 4)
    close(packets, packets.mean(axis=1, keepdims=True), "observed quartet multiplicities")
    # The flat color holonomy shifts two colors exactly to a zero momentum.
    defect = len(d) - np.linalg.matrix_rank(d, tol=1e-11)
    require(defect == (8 if case == 1 else 0), ("nullity", case, defect))
    xs = np.clip(packets.mean(axis=1), 0., 1.)
    if case == 1:
        xs[:2] = 0
        xs[np.abs(xs-1) < 1e-12] = 1
    a = np.array([1.])
    for x in xs:
        a = np.convolve(a, [x, 0, 1-x])
    require(len(a) == p+1 and np.all(a >= 0), "positive weights")
    require(np.flatnonzero(a)[0]*2 == defect, "first order")
    close(a.sum(), 1., "oriented endpoint")
    cap = 2*sum(1-xs)
    for j in range(p-1):
        require((cap-j)*a[j] <= (j+2)*a[j+2]+2e-12, "coefficient growth")
    degrees = np.arange(p+1)
    for m in (-1., -.75, 0., .05, .4, .85, 1., .13+.27j, -.22+.09j):
        dm = d+m*(E-d)
        value = pf(C @ dm)
        target = np.polynomial.polynomial.polyval(m, a)
        close(value, target, ("mass polynomial", case, m), 3e-11)
        close(value**2, np.linalg.det(dm), "orientation square")
    for m in (.05, .4, .85, 1.):
        w = a*m**degrees
        soft = m*np.trace((E-d) @ np.linalg.inv(d+m*(E-d)))
        close(2*(w @ degrees)/sum(w), soft, "pressure", 2e-9)
    # Independent complex perturbations of actual charged kernels.
    # Use a skew perturbation so that the displayed Pfaffians are literal.
    rng = np.random.default_rng(32971+case)
    base = C @ d
    for _ in range(3):
        b = rng.normal(size=base.shape)+1j*rng.normal(size=base.shape)
        delta = b-b.T
        delta *= 2e-6/np.linalg.norm(delta, ord=2)
        mass = .29
        drift = p*np.linalg.norm(delta, ord=2)/mass
        ref = abs(pf(C @ (d+mass*(E-d))))
        for length in (0, 2, 4, 8, 10, 16):
            keep = np.sort(rng.choice(len(d), len(d)-length, replace=False))
            ii = np.ix_(keep, keep)
            gap = abs(pf((base+delta)[ii])-pf(base[ii]))
            require(gap <= ref*mass**(-length/2)*drift*np.exp(drift)+1e-12,
                    ("perturbation bound", case, length))
    return int(defect)


def run():
    close(pf(C), 1., "charge orientation")
    require(np.linalg.matrix_rank(operator(links(0), False), tol=1e-11) < len(E),
            "seam control")
    defects = [check(operator(links(case)), case) for case in range(5)]
    print("PASS five AP link fields, nullities", defects,
          "45 complex pencil tests, 20 pressure tests and 90 minor bounds")


if __name__ == "__main__":
    run()
