"""Checks on the actual four-axis AP Wilson matrix and its finite trace polynomial."""
import os
for name in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[name] = "1"

from itertools import combinations, product
from math import pi, sqrt
import numpy as np
from scipy.sparse import bsr_matrix, eye, kron


def require(test, message):
    if not test:
        raise SystemExit("FAIL " + str(message))


N = 4
SITES = list(product(range(N), repeat=4))
POS = {x: j for j, x in enumerate(SITES)}
COUNT = len(SITES)
SIGMA = np.array([[[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]])
GAMMA = [np.kron(SIGMA[1], m) for m in SIGMA] + [np.kron(SIGMA[0], np.eye(2))]
CHIR = np.kron(SIGMA[2], np.eye(2))
J = np.kron(np.eye(2), 1j * SIGMA[1])
FWD = np.array([[POS[tuple((z + (mu == nu)) % N for nu, z in enumerate(x))]
                 for x in SITES] for mu in range(4)])
RADIUS = 7 / 8


def star(a):
    return a.swapaxes(-1, -2).conj()


def su2(v):
    r = np.linalg.norm(v, axis=-1)
    a = np.einsum("...i,ijk->...jk", v, SIGMA)
    return (np.cos(r)[..., None, None] * np.eye(2) +
            1j * np.sinc(r / pi)[..., None, None] * a)


def adj(u):
    basis = 1j * SIGMA
    image = u[..., None, :, :] @ basis @ star(u)[..., None, :, :]
    return -.5 * np.einsum("aij,...bji->...ab", basis, image).real


def collar_check(u):
    defects = []
    for a, b in combinations(range(4), 2):
        p = u[a] @ u[b, FWD[a]] @ star(u[a, FWD[b]]) @ star(u[b])
        defects.append(2 - np.trace(p, axis1=-2, axis2=-1).real)
    # Strict positivity of both bump factors at the identity.
    value = np.max(defects) * 240 ** 2
    require(value < 1, ("outside collar", value))
    return value


def wilson(u, ap=True):
    color = adj(u)
    perm = np.arange(COUNT + 1)
    h = kron(eye(COUNT), np.kron(3 * CHIR, np.eye(3)), format="csr")
    for mu, gamma in enumerate(GAMMA):
        hop = -CHIR @ (np.eye(4) - gamma) / 2
        seam = np.array([-1 if ap and x[mu] == N - 1 else 1 for x in SITES])
        blocks = np.kron(hop, color[mu]) * seam[:, None, None]
        move = bsr_matrix((blocks, FWD[mu], perm), shape=h.shape).tocsr()
        h = h + move + move.getH()
    h.eliminate_zeros()
    return h


def local_modes(h, x, degree):
    old = np.zeros((h.shape[0], 12), complex)
    start = POS[x] * 12
    old[start:start + 12] = np.eye(12)

    def read(v):
        return np.trace(v[start:start + 12])

    def reduced(v):
        return (113 / 4 * v - h @ (h @ v)) / 28

    new = reduced(old)
    modes = [read(old), read(new)]
    for _ in range(2, degree + 1):
        old, new = new, 2 * reduced(new) - old
        modes.append(read(new))
    return np.array(modes)


def plane_waves(theta):
    p = (2 * np.array(SITES) + 1) * pi / N
    p = np.vstack([p, p - 2 * theta, p + 2 * theta])
    x = 3 - np.cos(p).sum(axis=1)
    y = (np.sin(p) ** 2).sum(axis=1)
    return x, y, np.sqrt(x * x + y)


def coefficients(d):
    a = np.ones(d + 1)
    for k in range(d):
        a[k + 1] = a[k] * (k + .5) / (k + 1)
    w = np.diff(a, prepend=0.) * RADIUS ** np.arange(d + 1)
    modes = 4 * np.correlate(w, w, mode="full")[d:]
    modes[1:] *= 2
    return modes


def cut(lam, d):
    return np.polynomial.chebyshev.chebval((113 / 4 - lam ** 2) / 28, coefficients(d))


def run():
    rng = np.random.default_rng(419402)
    theta = np.array([.043, -.088, .13, .063])
    axis = np.zeros((4, COUNT, 3))
    axis[:, :, 2] = theta[:, None]
    flat = su2(axis)
    near = su2(1.4e-4 * rng.normal(size=axis.shape)) @ flat
    other = near.copy()
    p = POS[(1, 1, 1, 0)]
    other[3, p] = su2(np.array([.001, -.001, .0006])) @ other[3, p]
    collar = max(collar_check(x) for x in [flat, near, other])
    h = wilson(near)
    spin = kron(eye(COUNT), np.kron(J, np.eye(3)), format="csr")
    skew = np.max(np.abs((h.T @ spin - spin @ h).data), initial=0.)
    require(skew < 1e-13, "spin transpose")
    gauge = su2(rng.normal(size=(COUNT, 3)))
    moved = np.array([gauge @ near[a] @ star(gauge[FWD[a]]) for a in range(4)])
    q = bsr_matrix((np.kron(np.eye(4), adj(gauge)), np.arange(COUNT),
                    np.arange(COUNT + 1)), shape=h.shape).tocsr()
    equiv = np.max(np.abs((wilson(moved) - q @ h @ q.getH()).data), initial=0.)
    require(equiv < 3e-13, "gauge action")

    # Each site has the same free diagonal. Compute it in momentum space, including
    # the two charged adjoint colours shifted by ± twice the fundamental angle.
    origin = (0, 0, 0, 0)
    _, _, lam = plane_waves(theta)
    cells = local_modes(wilson(flat), origin, 16)
    cos = (113 / 4 - lam ** 2) / 28
    exact = 4 * np.polynomial.chebyshev.chebvander(cos, 16).sum(axis=0) / COUNT
    diag = np.max(np.abs(cells - exact))
    wrong = np.max(np.abs(local_modes(wilson(flat, ap=False), origin, 16) - exact))
    require(diag < 5e-12 and wrong > 1e-3, ("Fourier check", diag, wrong))
    for d in range(17):
        require(abs(cells[:d+1] @ coefficients(d) - 4 * cut(lam, d).sum() / COUNT) < 5e-12,
                "signed coefficients")

    v = local_modes(h, origin, 14)
    w = local_modes(wilson(other), origin, 14)
    far = np.max(np.abs(v[:3] - w[:3]))
    visible = np.max(np.abs(v - w))
    moved_diag = np.max(np.abs(v - local_modes(wilson(moved), origin, 14)))
    require(far < 1e-13 and visible > 1e-12 and moved_diag < 5e-12,
            ("locality", far, visible, moved_diag))

    x = np.linspace(.5, sqrt(199) / 2, 1025)
    worst = 0.
    for d in range(65):
        bound = 4 * RADIUS ** (d + 1)
        error = np.max(np.abs(cut(x, d) - x))
        worst = max(worst, error / bound)
        require(error <= bound + 3e-13, ("polynomial bound", d, error))
    print(f"PASS {h.shape[0]} AP modes, {COUNT} sites, collar witness {collar:.4f}, "
          f"Fourier error {diag:.3g}, gauge error {max(equiv, moved_diag):.3g}, "
          f"seam control {wrong:.3g}, distant perturbation {far:.3g}/{visible:.3g}, "
          f"{65 * len(x)} scalar samples, worst error/bound {worst:.3g}")


if __name__ == "__main__":
    run()
