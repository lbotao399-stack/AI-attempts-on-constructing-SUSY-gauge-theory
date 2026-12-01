"""Finite compact Wilson symbol and Schur replay for a downward log-band pulse."""

from math import cos, pi, sin

import numpy as np
import scipy.linalg as la


def gamma_matrices():
    pauli = [
        np.array([[0, 1], [1, 0]]),
        np.array([[0, -1j], [1j, 0]]),
        np.diag([1, -1]),
    ]
    return [np.kron(pauli[0], p) for p in pauli] + [np.kron(pauli[1], np.eye(2))]


def momenta(period, radius):
    step = 2 * pi / period
    return step * round(0.9 * radius / step), step * round(0.5 * radius / step), pi / period


def free_inverse_factors(r):
    wilson = np.sum(1 - np.cos(r))
    kinetic = np.sin(r)
    denominator = wilson**2 + kinetic @ kinetic
    return wilson / denominator, kinetic / denominator


def coefficient(p, q):
    value = 0.25 * cos(p[0])
    for sign in (-1, 1):
        r = p + sign * q
        a, b = free_inverse_factors(r)
        value += 0.25 * (a * cos(2 * p[0]) - b[0] * sin(2 * p[0]))
    return value


def check_narrow_packet():
    period, radius = 8192, 0.08
    p1, q2, p4 = momenta(period, radius)
    q = np.array([0.0, q2, 0.0, 0.0])
    low = np.array([p1, 0.0, 0.0, p4])
    step = 2 * pi / period
    choices = np.array([-1, 0, 1]) * step
    values = []
    for x in choices:
        for y in choices:
            for z in choices:
                p = low + np.array([x, y, z, 0])
                if np.linalg.norm(p - low) <= 0.01 * radius:
                    assert np.linalg.norm(p) < radius
                    assert np.linalg.norm(p + q) > radius
                    assert np.linalg.norm(p - q) > radius
                    values.append(coefficient(p, q))
    assert max(values) < -0.24
    continuum = 0.5 - 0.9**2 / (0.9**2 + 0.5**2)
    assert abs(coefficient(low, q) - continuum) < 0.004
    print(f"Both shifted packet supports are in the high band. Finite k={coefficient(low, q):.8f}, "
          f"continuum center k={continuum:.8f}.")


def actual_compact_matrix(period, radius, coupling, gamma):
    """The charged x2 slice of the exponentiated adjoint-link Wilson operator."""
    p1, q2, p4 = momenta(period, radius)
    p2 = 2 * pi * np.fft.fftfreq(period)
    positions = np.arange(period)
    field = np.cos(q2 * positions)
    shifted = p1 + coupling * field
    extra_scalar = np.fft.fft(cos(p1) - np.cos(shifted)) / period
    extra_kinetic = 1j * np.fft.fft(np.sin(shifted) - sin(p1)) / period
    shift = (positions[:, None] - positions[None, :]) % period
    identity = np.eye(4)
    d = (extra_scalar[shift][:, None, :, None] * identity[None, :, None, :]
         + extra_kinetic[shift][:, None, :, None] * gamma[0][None, :, None, :])
    for j, momentum in enumerate(p2):
        diag = ((3 - cos(p1) - cos(momentum) - cos(p4)) * identity
                + 1j * (sin(p1) * gamma[0] + sin(momentum) * gamma[1] + sin(p4) * gamma[3]))
        d[j, :, j, :] += diag
    keep = np.repeat(np.sqrt(p1**2 + p2**2 + p4**2) <= radius, 4)
    assert np.all(keep[:4])
    return d.reshape(4 * period, 4 * period), keep


def actual_schur(period, radius, coupling, gamma):
    matrix, keep = actual_compact_matrix(period, radius, coupling, gamma)
    high = ~keep
    return (matrix[np.ix_(keep, keep)] -
            matrix[np.ix_(keep, high)] @ la.solve(
                matrix[np.ix_(high, high)], matrix[np.ix_(high, keep)]
            ))


def check_exact_schur():
    period, radius = 96, 0.5
    p1, q2, p4 = momenta(period, radius)
    p = np.array([p1, 0.0, 0.0, p4])
    q = np.array([0.0, q2, 0.0, 0.0])
    assert np.linalg.norm(p) < radius < np.linalg.norm(p + q)
    expected = coefficient(p, q)
    assert expected < -0.2
    gamma = gamma_matrices()
    free = actual_schur(period, radius, 0.0, gamma)
    errors = []
    for h in (0.008, 0.004, 0.002):
        second = (actual_schur(period, radius, h, gamma)
                  + actual_schur(period, radius, -h, gamma) - 2 * free) / (2 * h**2)
        block = second[:4, :4]
        real = (block + block.conj().T) / 2
        error = np.linalg.norm(real - expected * np.eye(4), ord=2)
        errors.append(error)
        print(f"Exact charged-link Schur at N={period} and h={h:g}: "
              f"coefficient {np.trace(real).real / 4:.8f}, error {error:.4g}.")
    assert errors[2] < errors[1] / 3.8 < errors[0] / 3.8**2


if __name__ == "__main__":
    check_narrow_packet()
    check_exact_schur()
