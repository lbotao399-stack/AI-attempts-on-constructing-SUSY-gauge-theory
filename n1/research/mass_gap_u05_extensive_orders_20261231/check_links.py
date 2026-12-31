"""Small actual AP matrices and finite binomial cuts, without gauge integration.

SU(2) link, Clifford, Pfaffian and AP assembly conventions are from
check_links.py at 307b7e31a. The truncation and perturbation checks
here exercise the volume estimates on independent fields.
"""

import os
for name in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[name] = "1"

from itertools import product
import numpy as np
from scipy.special import betainc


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
    rng = np.random.default_rng(240614+case)
    minus = np.diag(np.exp(1j*np.array([1., -1.])*np.pi/(2*N)))
    u = {}
    for x in SITES:
        for mu in range(4):
            direction = rng.normal(size=3)
            direction /= np.linalg.norm(direction)
            z = np.einsum("a,aij->ij", direction, P)
            t = (0., 0., 1/50429952, .00082, .00071)[case]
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
    return h, val, v, d


def norm(a):
    return np.linalg.svd(a, compute_uv=False)[0]


def series(h, depth):
    z = E - h@h/256
    b = E.astype(complex)
    for j in reversed(range(1, depth)):
        b = E+((2*j-1)/(2*j))*z@b
    return (E+G@h@b/16)/2


def spectral(val, v, depth):
    # 1-I_z(d,1/2) = I_(1-z)(1/2,d), evaluated at 1-z = lambda^2/256.
    sign = np.sign(val)*betainc(.5, depth, val*val/256)
    return (E+G@((v*sign) @ v.conj().T))/2


def main():
    flat = links(0)
    h0, _, _, d0 = operator(flat)
    require(abs(pf(C)-1) < 1e-14, "orientation")
    for case in range(5):
        u = links(case)
        r = max(norm(u[k]-flat[k]) for k in u)
        h, val, v, d = operator(u)
        dh, dd = norm(h-h0), norm(d-d0)
        require(dh <= 24*r+1e-14 and dd <= 16416*dh+1e-14, "local Lipschitz")
        singular = np.linalg.svd(d, compute_uv=False)
        require(np.count_nonzero(singular < 1e-11) == (8 if case == 1 else 0),
                ("nullity", case))
        if case in (0, 2):
            require(r <= 1.0000001/(25214976*N), "inside numerical tube")
            require(singular[-1] >= 1/(64*N), "flat tube gap")
            require(abs(pf(C@d)) >= (64*N)**(-6*V), "vacuum bound")
        for k in (1, 7, 42, 128, 18000, 64500):
            a = spectral(val, v, k)
            if k <= 128:
                close(a, series(h, k), "Horner versus beta identity", 4e-12)
                require(np.linalg.eigvalsh((a+a.conj().T)/2)[0] > 1e-4,
                        "short cut accretive")
            close((C @ a).T, -C @ a, "truncated skew")
            require(norm(a-d) <= 256*(1023/1024)**k+3e-13, "sign tail")
            z = pf(C @ a)
            close(z*z, np.linalg.det(C @ a), "Pfaffian square")
            require(z.real >= -1e-10 and abs(z.imag) < 1e-10, "finite orientation")
            if k == 64500:
                close(a, d, "deep cut", 3e-13)
        print("case", case, "radius %.4g  min sigma %.4g  delta D %.4g" %
              (r, singular[-1], dd))
    require(np.linalg.matrix_rank(operator(flat, False)[-1], tol=1e-11) == 12*V-12,
            "periodic control")
    print("PASS 5 AP fields, 30 cuts, 20 direct recurrences and periodic control")


if __name__ == "__main__":
    main()
