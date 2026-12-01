"""Finite checks of the momentum weights and a non-accretive thermal Schur example."""

from itertools import product
from math import pi

import numpy as np


def check_shell_weights(n):
    rho = n**-0.5
    q = 2 * pi * (np.arange(n) - n // 2) / n
    axes = np.meshgrid(q, q, q, q, sparse=True, indexing="ij")
    distance = np.sqrt(sum(x**2 for x in axes))
    hat_squared = 4 * sum(np.sin(x / 2) ** 2 for x in axes)
    nonzero = distance > 0
    near = nonzero & (distance <= 2 * rho)
    low_sum = np.sum(1 / hat_squared[near]) / n**4 / rho**2
    cross_sum = np.sum(1 / (hat_squared[nonzero] *
                            (rho + distance[nonzero]))) / n**4
    assert 0 < low_sum < 1 and 0 < cross_sum < 1

    p0 = np.array([pi / n, 0., 0., 0.])
    q_flat = np.stack(np.broadcast_arrays(*axes), axis=-1)[nonzero]
    thermal = (q_flat + p0 + pi) % (2 * pi) - pi
    thermal_dist = np.linalg.norm(thermal, axis=1)
    assert np.all(thermal_dist >= np.linalg.norm(q_flat, axis=1) / 2 - 1e-13)
    print(f"N={n:2d}, scaled low variance sum {low_sum:.7f}, "
          f"weighted cross sum {cross_sum:.7f}")


def rotation(axis, angle):
    first, second = (axis + 1) % 3, (axis + 2) % 3
    out = np.eye(3)
    out[first, first] = out[second, second] = np.cos(angle)
    out[first, second], out[second, first] = -np.sin(angle), np.sin(angle)
    return out


def spin_matrices():
    pauli = [np.array([[0, 1], [1, 0]]),
             np.array([[0, -1j], [1j, 0]]), np.diag([1, -1])]
    zero = np.zeros((2, 2))
    return [np.diag([1, 1, -1, -1])] + [
        np.block([[zero, 1j * p], [-1j * p, zero]]) for p in pauli]


def hermitian_part(matrix):
    return (matrix + matrix.conj().T) / 2


def transfer_pair(n, indices, s, endpoint_mass, gamma):
    p = (2 * pi / n) * (np.array(indices) + np.array([.5, 0., 0., 0.]))
    r = p.copy()
    r[1] += pi
    even, odd = rotation(2, .031 * s), rotation(2, -.031 * s)
    avg, diff = (even + odd) / 2, (even - odd) / 2
    shifts = []
    for mu in range(4):
        if mu == 2:
            shifts.append(np.exp(1j * p[mu]) * np.block([[avg, diff], [diff, avg]]))
        else:
            link = rotation(1, .024 * s) if mu == 1 else np.eye(3)
            shifts.append(np.kron(np.diag(np.exp(1j * np.array([p[mu], r[mu]]))), link))
    w = 4 * np.eye(6) - sum(hermitian_part(u) for u in shifts)
    d = np.kron(w-endpoint_mass*s*s*np.eye(6), np.eye(4))
    d += sum(np.kron((u-u.conj().T)/2, gm) for u, gm in zip(shifts, gamma))
    return d


def check_compact_fixture():
    n, t = 6, .16
    gamma = spin_matrices()
    original_rows = [np.hstack([np.eye(12), sign * np.eye(12)]) for sign in (1, -1)]
    for s in (0., .5, 1.):
        gram = np.zeros((2, 12))
        min_hs, min_low_gap, max_coupling = np.inf, np.inf, 0.
        for ix in product(range(n), range(n // 2), range(n), range(n)):
            d = transfer_pair(n, ix, s, t, gamma)
            # Only the first momentum in these two sectors lies in the fixed low band.
            offset = 12 if ix[0] in (0, n - 1) and ix[1:] == (0, 0, 0) else 0
            high = d[offset:, offset:]
            hh = hermitian_part(high)
            assert np.linalg.eigvalsh(hh)[0] > 0
            for parity, rows in enumerate(original_rows):
                e_h = rows[:, offset:]
                gram[parity] += np.diag(e_h @ np.linalg.solve(hh, e_h.conj().T)).real
            if not offset:
                continue
            b, upper = d[offset:, :offset], d[:offset, offset:]
            shear = np.linalg.solve(high, b)
            schur = d[:offset, :offset] - upper @ shear
            sigma = np.linalg.svd(schur, compute_uv=False)[-1]
            min_low_gap = min(min_low_gap, sigma)
            min_hs = min(min_hs, np.linalg.eigvalsh(hermitian_part(schur))[0])
            max_coupling = max(max_coupling, np.linalg.norm(b))
            low_inv, hi_inv = np.linalg.inv(schur), np.linalg.inv(high)
            right = upper @ hi_inv
            reconstructed = np.block([[low_inv, -low_inv @ right],
                                      [-shear @ low_inv, hi_inv + shear @ low_inv @ right]])
            np.testing.assert_allclose(reconstructed, np.linalg.inv(d), atol=1e-12)
            for parity, rows in enumerate(original_rows):
                low_rows = rows[:, :offset] - rows[:, offset:] @ shear
                gram[parity] += np.sum(np.abs(low_rows)**2, axis=1) / sigma
        assert min_low_gap > .4 and gram.max() / n**4 < 4
        if s == 1.:
            assert min_hs < -.02 and max_coupling > .02
        print(f"s={s:.1f}, low Re gap {min_hs:+.7f}, low singular gap {min_low_gap:.7f}, "
              f"maximum two-parity row bound {gram.max()/n**4:.7f}")


if __name__ == "__main__":
    for n in (12, 16, 24, 32):
        check_shell_weights(n)
    check_compact_fixture()
