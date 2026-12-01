"""Replay the all-degree source criterion on one compact Wilson background."""

from itertools import product
from math import pi

import numpy as np


def gamma_matrices():
    pauli = [np.array([[0, 1], [1, 0]]),
             np.array([[0, -1j], [1j, 0]]), np.diag([1, -1])]
    zero = np.zeros((2, 2))
    gamma = [np.diag([1, 1, -1, -1])]
    gamma.extend(np.block([[zero, 1j * p], [-1j * p, zero]]) for p in pauli)
    c = np.array([[0, 1], [-1, 0]])
    charge = np.kron(np.eye(3), np.block([[zero, c], [c, zero]]))
    return gamma, charge


def rotation(axis, angle):
    """Adjoint image of the constant fundamental SU(2) link."""
    i, j = (axis + 1) % 3, (axis + 2) % 3
    result = np.eye(3)
    result[i, i] = result[j, j] = np.cos(angle)
    result[i, j], result[j, i] = -np.sin(angle), np.sin(angle)
    return result


def real_part(matrix):
    return (matrix + matrix.conj().T) / 2


def wilson_blocks(momentum, links, gamma):
    shifts = [np.exp(1j * p) * u for p, u in zip(momentum, links)]
    w = 4 * np.eye(3) - sum(real_part(u) for u in shifts)
    a = sum(np.kron((u - u.conj().T) / 2, g)
            for u, g in zip(shifts, gamma))
    return w, a


def schur_diagonal(w, a, t, cut, check_exact):
    energies, color_basis = np.linalg.eigh(w)
    basis = np.kron(color_basis, np.eye(4))
    a = basis.conj().T @ a @ basis
    low = 4 * np.count_nonzero(energies < cut)
    h = np.repeat(energies - t, 4)
    high = np.diag(h[low:])
    np.testing.assert_array_less(0., h[low:])
    high_frame = basis[:, low:]
    high_rows = high_frame / np.sqrt(h[low:])
    gram_diagonal = np.diag(high_rows @ high_rows.conj().T).real.copy()
    if low == 0:
        return gram_diagonal, energies[0], np.inf, 0

    a_high = a[low:, low:]
    coupling = a[low:, :low]
    g = np.linalg.inv(high + a_high)
    s = a[:low, :low] + np.diag(h[:low]) + coupling.conj().T @ g @ coupling
    h_s = real_part(s)
    high_reweighted = high + a_high @ np.linalg.solve(high, a_high.conj().T)
    np.testing.assert_allclose(np.linalg.inv(high_reweighted), real_part(g),
                               rtol=1e-9, atol=1e-10)
    np.testing.assert_allclose(h_s, np.diag(h[:low]) + coupling.conj().T
                               @ np.linalg.solve(high_reweighted, coupling),
                               atol=1e-13)
    gap = np.min(np.linalg.eigvalsh(h_s))
    assert gap > 0.
    shear = g @ coupling
    low_rows = basis[:, :low] - high_frame @ shear
    gram_diagonal += np.diag(low_rows @ np.linalg.solve(h_s, low_rows.conj().T)).real

    if check_exact:
        schur_inv = np.linalg.inv(s)
        upper = coupling.conj().T @ g
        predicted = np.block([[schur_inv, schur_inv @ upper],
                              [-shear @ schur_inv, g - shear @ schur_inv @ upper]])
        np.testing.assert_allclose(predicted, np.linalg.inv(a + np.diag(h)),
                                   rtol=1e-9, atol=1e-9)
    return gram_diagonal, energies[0], gap, low


def main():
    n, t, cut = 12, 0.000187, 0.0006
    links = [rotation(i % 3, theta)
             for i, theta in enumerate((pi / n, 0.015, 0.0225, 0.))]
    assert np.linalg.norm(links[0] @ links[1] - links[1] @ links[0]) > 1e-3
    gamma, charge = gamma_matrices()
    diagonal, min_w, min_s, dim_low = np.zeros(12), np.inf, np.inf, 0
    for indices in product(range(n), repeat=4):
        p = (2 * pi / n) * (np.asarray(indices) + np.array([0.5, 0., 0., 0.]))
        w, a = wilson_blocks(p, links, gamma)
        gram, local_w, local_s, local_low = schur_diagonal(w, a, t, cut, True)
        if local_low:
            w_neg, a_neg = wilson_blocks(-p, links, gamma)
            d = np.kron(w-t*np.eye(3), np.eye(4)) + a
            d_neg = np.kron(w_neg-t*np.eye(3), np.eye(4)) + a_neg
            np.testing.assert_allclose(d.T @ charge, charge @ d_neg, atol=1e-13)
        diagonal += gram
        min_w, min_s, dim_low = min(min_w, local_w), min(min_s, local_s), dim_low + local_low

    max_h = np.max(diagonal) / n**4
    assert dim_low == 8 and min_w-t < -4e-6 and min_s > 9e-6
    assert 0. < max_h < 3.
    print(f"{n**4} exact momentum blocks evaluated in floating point, retained dimension {dim_low}")
    print(f"min(W-t I)={min_w-t:+.10e}, min(Re S)={min_s:+.10e}, max local h={max_h:.9f}")


if __name__ == "__main__":
    main()
