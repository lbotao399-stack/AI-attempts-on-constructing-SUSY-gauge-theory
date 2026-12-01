"""Same-action Wilson fields with different normalized mass probes."""

from itertools import product

import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import splu
from scipy.special import ive
from scipy.spatial.transform import Rotation


PERIODS = (9, 3, 3, 3)
SITES = tuple(product(*(range(n) for n in PERIODS)))
INDEX = {site: i for i, site in enumerate(SITES)}
ANCHOR_DEFECT = (0, 1, 0, 0)
REMOTE_DEFECT = (5, 0, 0, 0)
PAULI = tuple(np.array(a, dtype=complex) for a in
              ([[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]))
GAMMA = tuple(np.kron(PAULI[0], a) for a in PAULI) + (np.kron(PAULI[1], np.eye(2)),)


def step(site, j):
    x = list(site)
    x[j] = (x[j] + 1) % PERIODS[j]
    return tuple(x)


def matrix_from_blocks(blocks, shape):
    coordinates = np.arange(12)
    rows = np.concatenate([np.repeat(12 * i + coordinates, 12) for i, _, _ in blocks])
    cols = np.concatenate([np.tile(12 * j + coordinates, 12) for _, j, _ in blocks])
    values = np.concatenate([a.ravel() for _, _, a in blocks])
    return coo_matrix((values, (rows, cols)), shape=shape).tocsc()


def base_matrices(mass):
    hoppings, rows = [], []
    for x, i in INDEX.items():
        hoppings.append((i, i, (4 + mass) * np.eye(12)))
        rows.append((x[0] // 3, i, np.eye(12) / 9))
        for mu, gamma in enumerate(GAMMA):
            j = INDEX[step(x, mu)]
            seam = -1 if mu == 3 and x[mu] == PERIODS[mu] - 1 else 1
            hoppings.append((i, j, -seam * np.kron((np.eye(4) - gamma) / 2, np.eye(3))))
            hoppings.append((j, i, -seam * np.kron((np.eye(4) + gamma) / 2, np.eye(3))))
    dim = 12 * len(SITES)
    D = matrix_from_blocks(hoppings, (dim, dim))
    Q = matrix_from_blocks(rows, (36, dim))
    return splu((D + Q.conj().T @ Q).tocsc()), Q


def retained_rows(defect, theta, g):
    if g is None:
        return np.tile(np.eye(12), (3, 1))
    # For y=1 the path uses B_0 inverse. For y=2 it uses B_2 forward.
    rows = [np.eye(12)]
    for coarse, orientation in ((0, -1), (2, 1)):
        hits = 0
        for r in product(range(3), repeat=4):
            start = ((3 * coarse + r[0]) % PERIODS[0], *r[1:])
            hits += int(defect in (start, step(start, 0), step(step(start, 0), 0)))
        fraction = hits / 81
        path_average = 1 - fraction + fraction * np.exp(0.5j * theta)
        t = 4 * abs(path_average) / g**2
        adjoint = Rotation.from_rotvec([0, 0, 2 * orientation * np.angle(path_average)]).as_matrix()
        attenuation = ive(3, t) / ive(1, t)
        rows.append(np.kron(np.eye(4), attenuation * adjoint))
    return np.vstack(rows)


def response(factor, Q, defect, theta, g=None):
    source = retained_rows(defect, theta, g).astype(complex)
    dim = Q.shape[1]
    endpoints = [INDEX[defect], INDEX[step(defect, 0)]]
    local = np.r_[np.arange(12 * endpoints[0], 12 * (endpoints[0] + 1)),
                 np.arange(12 * endpoints[1], 12 * (endpoints[1] + 1))]
    embed = np.zeros((dim, 24), dtype=complex)
    embed[local] = np.eye(24)
    G_rows = factor.solve(embed)
    G2_rows = factor.solve(G_rows)
    changed = Rotation.from_rotvec([0, 0, theta]).as_matrix() - np.eye(3)
    edge = np.zeros((24, 24), dtype=complex)
    edge[:12, 12:] = -np.kron((np.eye(4) - GAMMA[0]) / 2, changed)
    edge[12:, :12] = -np.kron((np.eye(4) + GAMMA[0]) / 2, changed.T)
    edit = np.linalg.solve(np.eye(24) + edge @ G_rows[local], edge)
    inverse_rows = factor.solve(Q.conj().T @ source)
    correction = Q @ (G_rows @ edit @ inverse_rows[local])
    M = np.trace((source - Q @ inverse_rows + correction)[:12]).real / 12
    H_difference = -0.5 * np.trace(edit @ G2_rows[local]).real
    return M, H_difference


def check():
    theta = 0.18
    target = 8 * (1 - np.cos(theta)) / 81
    mass = 256
    factor, Q = base_matrices(mass)
    a = np.array(response(factor, Q, ANCHOR_DEFECT, theta))
    b = np.array(response(factor, Q, REMOTE_DEFECT, theta))
    scaled = (a - b) * np.array([12 * mass**2, mass**3])
    assert np.all(abs(scaled / target - 1) < 0.06)
    print(f"Large-m internal-edge coefficient {target:.10g}, scaled probe and sea {scaled}")

    mass = -1 / 7000
    factor, Q = base_matrices(mass)
    for g in (None, 0.15):
        a = np.array(response(factor, Q, ANCHOR_DEFECT, theta, g))
        b = np.array(response(factor, Q, REMOTE_DEFECT, theta, g))
        differences = a - b
        assert np.all(abs(differences) > 1e-10)
        print(f"Admitted m={mass:.9g}, conditional gauge coupling {g}: "
              f"probe/gauge difference {differences[0]:+.10g}, sea difference {differences[1]:+.10g}")


if __name__ == "__main__":
    check()
