import numpy as np


def projected_coordinate_ratio(q, a):
    gradient = np.exp(1j * q) - 1
    shifted = np.exp(1j * (q + a)) - 1
    transfer = np.diag(np.expm1(1j * a) / (1j * a))
    _, _, vh = np.linalg.svd(gradient.conj()[None, :], full_matrices=True)
    transverse = vh.conj().T[:, 1:]
    physical_slice = transfer @ transverse
    physical_gradient = shifted[:, None]
    length = np.vdot(shifted, shifted).real
    hessian = length * np.eye(4) - np.outer(shifted, shifted.conj())
    lifted_hessian = physical_slice.conj().T @ hessian @ physical_slice
    metric = np.column_stack((physical_gradient, physical_slice))
    chart_weight = abs(np.linalg.det(metric))**2 / np.linalg.det(lifted_hessian).real
    np.testing.assert_allclose(chart_weight, length**-2, rtol=4e-13)


def temporal_grid(period, thermal):
    axes = [2 * np.pi * np.fft.fftfreq(period)] * 4
    if thermal:
        axes[0] = axes[0] + np.pi / period
    grid = np.stack(np.meshgrid(*axes, indexing="ij"), axis=-1).reshape(-1, 4)
    return grid if thermal else grid[1:]


def zero_momentum_hessians(period):
    q = temporal_grid(period, False)
    norm = np.sum(4 * np.sin(q / 2)**2, axis=1)
    d1 = 2 * np.sin(q)
    d2 = np.zeros((len(q), 4, 4))
    diagonal = np.arange(4)
    d2[:, diagonal, diagonal] = 2 * np.cos(q)
    gauge = d2 / norm[:, None, None] - (
        d1[:, :, None] * d1[:, None, :] / norm[:, None, None]**2
    )
    gauge = gauge.sum(axis=0) / period**2

    q = temporal_grid(period, True)
    sine = np.sin(q)
    cosine = np.cos(q)
    wilson = -1.2 / period + np.sum(1 - cosine, axis=1)
    delta = wilson**2 + np.sum(sine*sine, axis=1)
    d1 = 2 * sine * (wilson[:, None] + cosine)
    d2 = 2 * sine[:, :, None] * sine[:, None, :]
    d2[:, diagonal, diagonal] += (
        2 * wilson[:, None] * cosine + 2 * (cosine**2 - sine**2)
    )
    sea = d2 / delta[:, None, None] - (
        d1[:, :, None] * d1[:, None, :] / delta[:, None, None]**2
    )
    sea = sea.mean(axis=0) * period**2
    np.testing.assert_allclose(gauge, np.diag(np.diag(gauge)), atol=2e-13)
    np.testing.assert_allclose(sea, np.diag(np.diag(sea)), atol=2e-13)
    return np.diag(gauge), np.diag(sea)


if __name__ == "__main__":
    q = np.array([0.4, -0.8, 1.2, 2.1])
    for a in (np.array([0.25, 0.02, -0.3, 0.1]), np.array([0.2, -0.6, 0.7, 0.4])):
        projected_coordinate_ratio(q, a)
    for n in (6, 9, 12, 18, 24):
        gauge, sea = zero_momentum_hessians(n)
        print(f"N={n:2}, N^2-scaled gauge Hessian {gauge}, sea Hessian {sea}")
    print("Logarithmic-slice coarea and thermal flat determinant Hessians replayed.")
