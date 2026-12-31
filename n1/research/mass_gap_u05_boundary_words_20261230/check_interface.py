"""Independent Wilson stencil checks on four-axis AP tori, including both faces."""

import os
for name in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[name] = "1"

from functools import lru_cache
from math import pi
import numpy as np
from scipy.sparse import bsr_matrix, eye, kron

SIGMA = np.array([[[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]])
GAMMA = [np.kron(SIGMA[1], m) for m in SIGMA] + [np.kron(SIGMA[0], np.eye(2))]
CHI = np.kron(SIGMA[2], np.eye(2))
HOP = [-CHI @ (np.eye(4) - g) / 2 for g in GAMMA]
BASIS = 1j * SIGMA


def require(test, message):
    if not test:
        raise SystemExit("FAIL " + str(message))


def close(x, y, reason):
    require(np.max(np.abs(x-y)) < 2e-12, reason)


def move(n, x, mu, delta):
    v = list(x)
    v[mu] = (v[mu] + delta) % n
    return tuple(v)


def flip(n, x, a):
    return move(n, x, a, -1-2*x[a])


def inner(n, x, a, k):
    return n//2 + k+1 <= x[a] and x[a] + k+1 < n


def edge(n, x, a, k):
    return not inner(n, x, a, k) and not inner(n, flip(n, x, a), a, k)


@lru_cache(maxsize=None)
def link(n, x, mu, sample=0):
    v = np.random.default_rng([49103, n, *x, mu, sample]).normal(size=3)
    # Every adjacent product of four basic links is at operator norm distance
    # <= .0036 from one, inside the strict collar 1/240. mu=4 denotes gauge.
    r = .8 if mu == 4 else .0009
    v *= r / np.linalg.norm(v)
    return np.cos(r)*np.eye(2) + np.sinc(r/pi)*np.einsum("i,ijk->jk", v, BASIS)


def adj(u):
    image = u[:, None, :, :] @ BASIS @ u.conj().transpose(0, 2, 1)[:, None]
    return -.5 * np.einsum("aij,nbji->nab", BASIS, image).real


def ball(n, root, k):
    points = {root}
    frontier = points
    for _ in range(k):
        frontier = {move(n, x, mu, d) for x in frontier
                    for mu in range(4) for d in (-1, 1)} - points
        points |= frontier
    return sorted(points)


def cells(n, x, u, degree, ap=True):
    # A contributing walk has length <=2*degree and returns to the source.
    # A ball of radius degree therefore suffices, even at an AP seam.
    patch = ball(n, x, degree)
    pos = {z: i for i, z in enumerate(patch)}
    h = kron(eye(len(patch)), np.kron(3*CHI, np.eye(3)), format="csr")
    for mu in range(4):
        edges = [(y, move(n, y, mu, 1)) for y in patch if move(n, y, mu, 1) in pos]
        seam = np.array([-1 if ap and y[mu] == n-1 else 1 for y, _ in edges])
        blocks = np.kron(HOP[mu], adj(np.array([u(y, mu) for y, _ in edges])))
        blocks *= seam[:, None, None]
        indexes = np.array([pos[z] for _, z in edges])
        pointers = np.zeros(len(patch)+1, dtype=int)
        pointers[[pos[y]+1 for y, _ in edges]] = 1
        part = bsr_matrix((blocks, indexes, pointers.cumsum()), shape=h.shape).tocsr()
        h = h + part + part.getH()
    h.eliminate_zeros()
    start = pos[x]*12
    v = np.zeros((h.shape[0], 12), complex)
    v[start:start+12] = np.eye(12)

    def apply(w):
        return ((113/4)*w - h @ (h @ w))/28

    def read(w):
        return np.trace(w[start:start+12])

    a, b = v, apply(v)
    out = [read(a), read(b)]
    for _ in range(2, degree+1):
        a, b = b, 2*apply(b)-a
        out.append(read(b))
    out = np.array(out)
    close(out.imag, 0, "Hermitian diagonal")
    close(out[1], (12*113/4-156)/28, "first mode")
    return out.real


def run():
    gaps = []
    for n in (2, 4, 6, 8, 12, 40):
        for k in range(n+2):
            layers = []
            for j in range(n):
                x = (0, 0, j, 0)
                marks = (inner(n, x, 2, k), inner(n, flip(n, x, 2), 2, k), edge(n, x, 2, k))
                require(sum(marks) == 1, "partition")
                layers.append(int(marks[2]))
            require(sum(layers) == min(n, 4*(k+1)), "two face count")
    for n, degree in [(2, 4), (4, 5), (40, 3)]:
        def u(x, mu):
            return link(n, x, mu)

        def gauged(x, mu):
            return link(n, x, 4) @ u(x, mu) @ link(n, move(n, x, mu, 1), 4).conj().T

        for a in range(4):
            def reflected(x, mu):
                y = flip(n, x, a)
                return u(move(n, y, a, -1), a).conj().T if a == mu else u(y, mu)

            x = move(n, (0, 0, 0, 0), a, n-1)
            base = cells(n, x, u, degree)
            close(base, cells(n, x, gauged, degree), "gauge")
            close(base, cells(n, flip(n, x, a), reflected, degree), "mirror")
            if n == 4:
                gaps.append(abs(base - cells(n, x, u, degree, ap=False)).max())
            if n == 40:
                width = 2*(degree+1)

                def perturbed(y, mu):
                    return u(y, mu) if edge(n, y, a, width) else link(n, y, mu, 1)

                for r in (0, n//2-1, n//2, n-1, degree):
                    z = move(n, x, a, r-x[a])
                    require(edge(n, z, a, degree), "edge selection")
                    close(cells(n, z, u, degree), cells(n, z, perturbed, degree), "exact strip")
                core = move(n, x, a, 3*n//4-x[a])
                require(not edge(n, core, a, width), "nonempty complement")
                require(abs(cells(n, core, u, degree) -
                            cells(n, core, perturbed, degree)).max() > 1e-11, "core control")
    require(min(gaps) > 1e-5, "missing AP winding signal")
    print(f"PASS interface stencil, 4 axes, 2/4/40 tori, minimum seam signal {min(gaps):.3g}")


if __name__ == "__main__":
    run()
