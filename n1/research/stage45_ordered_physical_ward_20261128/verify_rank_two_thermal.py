"""Replay the helical compact rank-two Wilson zero and complete Ward rows."""

import numpy as np
from scipy.optimize import root


ZERO = np.zeros((2, 2))
PAULI = [
    np.array([[0, 1], [1, 0]]),
    np.array([[0, -1j], [1j, 0]]),
    np.diag([1, -1]),
]
GAMMA = np.array([
    np.diag([1, 1, -1, -1]),
    *(np.block([[ZERO, -1j * s], [1j * s, ZERO]]) for s in PAULI),
])
GAMMA5 = GAMMA[0] @ GAMMA[1] @ GAMMA[2] @ GAMMA[3]
CHARGE = GAMMA[0] @ GAMMA[2]
KRAMERS = GAMMA[1] @ GAMMA[3]
SPIN = np.eye(4)
COLOR = np.eye(3)
POSITIVE_COLOR = np.array([1, 1j, 0]) / np.sqrt(2)


def product(first, second):
    a, x = first[0], first[1:]
    b, y = second[0], second[1:]
    return np.r_[a * b - x @ y, a * y + b * x + np.cross(x, y)]


def inverse(link):
    return np.r_[link[0], -link[1:]]


def link(axis, angle):
    return np.r_[np.cos(angle / 2), np.sin(angle / 2) * axis]


def adjoint(value):
    return np.column_stack([
        product(product(value, np.r_[0, axis]), inverse(value))[1:] for axis in COLOR
    ])


def helix(angle):
    return np.array([np.cos(angle), np.sin(angle), 0])


def field(period, u, a, b, controls):
    lam, beta, gamma = controls
    eta = np.pi / period
    q = 6 * eta
    theta = np.arccos(1 - u - lam)
    half = link(COLOR[2], (eta + beta) / 2)
    third = link(COLOR[2], gamma / 2)
    return np.array([
        [
            product(product(half, link(helix(q * (t + 0.5)), a)), half),
            link(COLOR[0], theta),
            link(COLOR[1], theta),
            product(product(third, link(helix(q * t + np.pi / 2), b)), third),
        ]
        for t in range(period)
    ])


def hermitian_wilson(links, mass):
    period = len(links)
    dimension = 12 * period
    operator = (4 + mass) * np.eye(dimension, dtype=complex)
    for t, site in enumerate(links):
        rows = slice(12 * t, 12 * (t + 1))
        for mu, value in enumerate(site):
            next_time = (t + (mu == 0)) % period
            cols = slice(12 * next_time, 12 * (next_time + 1))
            rotation = adjoint(value)
            if mu == 0 and next_time == 0:
                rotation = -rotation
            operator[rows, cols] -= np.kron(rotation, (SPIN - GAMMA[mu]) / 2)
            operator[cols, rows] -= np.kron(rotation.T, (SPIN + GAMMA[mu]) / 2)
    return np.kron(np.eye(3 * period), GAMMA5) @ operator


def subspace(period):
    loc_time = np.arange(period)
    eta = np.pi / period
    q = 6 * eta
    plane = np.exp(1j * eta * loc_time) / np.sqrt(period)
    chirality = (SPIN - 1j * GAMMA[1] @ GAMMA[2]) / 2
    eigval, eigvec = np.linalg.eigh(chirality)
    keep = eigvec[:, eigval > 0.5]
    physical = np.kron(plane[:, None], np.kron(POSITIVE_COLOR[:, None], keep))
    sector = np.kron(
        np.exp(1j * np.outer(loc_time, eta + q * np.arange(period // 3)))
        / np.sqrt(period),
        np.eye(12),
    )
    coords = sector.conj().T @ physical
    unitary, _ = np.linalg.qr(coords, mode="complete")
    basis = sector @ unitary
    reduced_gamma5 = (
        basis[:, :2].conj().T @ np.kron(np.eye(3 * period), GAMMA5) @ basis[:, :2]
    )
    return basis, reduced_gamma5


def reduction(links, mass, basis):
    h = basis.conj().T @ hermitian_wilson(links, mass) @ basis
    mix = np.linalg.solve(h[2:, 2:], h[2:, :2])
    return h[:2, :2] - h[:2, 2:] @ mix, mix


def scalar_rho(period, u):
    eta = np.pi / period
    q = 6 * eta
    h = eta + q
    s2 = u * (2 - u)
    aa = u + 1 - np.cos(h) + s2
    bb = np.sin(h) + s2 / np.tan(q / 2)
    return (np.cos(h / 2) * u - s2 * np.sin(eta / 2) / np.sin(q / 2)) / (aa**2 + bb**2)


def clover(links, time, mu, nu):
    paths = (
        ((mu, 1), (nu, 1), (mu, -1), (nu, -1)),
        ((nu, 1), (mu, -1), (nu, -1), (mu, 1)),
        ((mu, -1), (nu, -1), (mu, 1), (nu, 1)),
        ((nu, -1), (mu, 1), (nu, 1), (mu, -1)),
    )
    values = []
    for path in paths:
        out = np.array([1.0, 0.0, 0.0, 0.0])
        t = time
        for axis, sign in path:
            if sign < 0 and axis == 0:
                t = (t - 1) % len(links)
            value = links[t, axis]
            out = product(out, value if sign > 0 else inverse(value))
            if sign > 0 and axis == 0:
                t = (t + 1) % len(links)
        values.append(out[1:])
    return np.mean(values, axis=0)


def physical_rows(links, spinor, time):
    here = spinor.reshape(len(links), 3, 4)[time]
    e = sum(
        GAMMA[0] @ GAMMA[mu] @ (clover(links, time, 0, mu) @ here)
        for mu in range(1, 4)
    )
    b = sum(
        GAMMA[mu] @ GAMMA[nu] @ (clover(links, time, mu, nu) @ here)
        for mu in range(1, 4) for nu in range(mu + 1, 4)
    )
    # Quaternion curvature units, a common factor two below generator units.
    return e + b, GAMMA[0] @ e, GAMMA[0] @ (b - e)


def trace_pair(sink, probe, gamma):
    antiprobe = KRAMERS @ probe.conjugate()
    antisink = KRAMERS @ sink.conjugate()
    return np.trace(CHARGE @ gamma @ (
        np.outer(sink, antiprobe) - np.outer(antisink, probe)
    )).real


def check_period(period):
    u = 0.6514025 / np.log(period)
    eps = 4e-4
    a, b = eps, eps / 2
    basis, r_direction = subspace(period)
    rho = scalar_rho(period, u)
    assert rho > 0
    spatial_trace = []
    for first, second in ((a, b), (a, -b), (-a, b), (-a, -b)):
        k, _ = reduction(field(period, u, first, second, (0, 0, 0)), -u, basis)
        spatial_trace.append(np.trace(k).real / 2)
    mixed = np.dot([1, -1, -1, 1], spatial_trace) / (4 * a * b)
    np.testing.assert_allclose(mixed, rho, rtol=5e-4, atol=6e-9)

    def equation(variables):
        *controls, r = variables * (a * b)
        k, _ = reduction(field(period, u, a, b, controls), -u, basis)
        diff = (k - r * (np.eye(2) + r_direction)) / (a * b)
        return [diff[0, 0].real, diff[1, 1].real, diff[0, 1].real, diff[0, 1].imag]

    solved = root(equation, [0, 0, 0, rho], tol=1e-8)
    assert np.linalg.norm(equation(solved.x)) < 8e-8, solved.message
    *controls, r = solved.x * (a * b)
    links = field(period, u, a, b, controls)
    k, mix = reduction(links, -u, basis)
    eigenvalues, eigenvectors = np.linalg.eigh(k)
    assert 0 < eigenvalues[1]
    np.testing.assert_allclose(eigenvalues[0], 0, atol=2e-13)
    np.testing.assert_allclose(eigenvalues[1] / (2 * a * b), rho, rtol=1e-3, atol=6e-9)
    inside = eigenvectors[:, 0]
    mode = basis @ np.r_[inside, -mix @ inside]
    mode /= np.linalg.norm(mode)
    np.testing.assert_allclose(hermitian_wilson(links, -u) @ mode, 0, atol=5e-13)

    t = period // 3
    probe, _, _ = physical_rows(links, mode, 0)
    c_sink, _, _ = physical_rows(links, mode, t)
    _, t_minus, _ = physical_rows(links, mode, t - 1)
    _, t_plus, _ = physical_rows(links, mode, t + 1)
    c = [trace_pair(c_sink, probe, gamma) for gamma in (SPIN, GAMMA[0])]
    tau = [trace_pair((t_plus - t_minus) / 2, probe, gamma) for gamma in (SPIN, GAMMA[0])]
    determinant = np.linalg.det(np.column_stack((c, tau)))
    assert c[0] < 0 and tau[1] > 0 and determinant < 0
    print(f"N={period}, mixed Hess={mixed:.9g}, Schur gap={eigenvalues[1]:.9g}, "
          f"(c1,tau2,delta)=({c[0]:.4g},{tau[1]:.4g},{determinant:.4g})")


if __name__ == "__main__":
    for n in (27, 45, 81):
        check_period(n)
