from itertools import combinations, permutations, product
from math import pi

import numpy as np


PLANES = list(combinations(range(4), 2))
IDENTITY = np.eye(4)


def clifford():
    zero = np.zeros((2, 2))
    pauli = (
        np.array([[0, 1], [1, 0]]),
        np.array([[0, -1j], [1j, 0]]),
        np.diag([1, -1]),
    )
    return [np.diag([1, 1, -1, -1]), *(
        np.block([[zero, -1j * s], [1j * s, zero]]) for s in pauli
    )]


GAMMA = clifford()
GAMMA_PLANES = [GAMMA[mu] @ GAMMA[nu] for mu, nu in PLANES]


def ad(x):
    first, second, third = x
    return np.array(
        [[0, -third, second], [third, 0, -first], [-second, first, 0]]
    )


def source_rows(toron):
    planes = [np.cross(toron[mu], toron[nu]) for mu, nu in PLANES]
    full = []
    electric = []
    for color in range(3):
        full.append(sum(plane[color] * spin for plane, spin in zip(planes, GAMMA_PLANES)))
        electric.append(sum(plane[color] * spin for plane, spin in zip(
            planes[:3], GAMMA_PLANES[:3]
        )))
    return np.hstack(full), np.hstack(electric), np.vstack(full)


def exact_harmonic_scalar(toron, period):
    h = 1 / period
    a = h / 2
    generators = [ad(x) for x in toron]
    chi, electric, probe = source_rows(toron)
    traces = []
    for index in range(period):
        u = (2 * index + 1) * pi / period
        b = -1j * a / np.tan(u / 2)
        free = np.kron(np.eye(3), a * IDENTITY + b * GAMMA[0])
        first = np.kron(generators[0], np.cos(u) * GAMMA[0] - 1j * np.sin(u) * IDENTITY)
        first += sum(np.kron(generators[i], GAMMA[i]) for i in range(1, 4))
        second = np.kron(
            generators[0] @ generators[0],
            a * (-np.cos(u) * IDENTITY + 1j * np.sin(u) * GAMMA[0]),
        )
        second -= sum(
            np.kron(generators[i] @ generators[i], a * IDENTITY) for i in range(1, 4)
        )
        inverse = free @ first @ free @ first @ free - free @ second @ free
        traces.append([-np.trace(row @ inverse @ probe) for row in (chi, electric)])
    return np.array(traces)


def check_harmonic_cancellation(toron):
    sequence = []
    for period in (6, 9, 12):
        average = np.mean(
            [exact_harmonic_scalar(toron[list(perm)], period)
             for perm in permutations(range(4))],
            axis=0,
        )
        # Only the local Wilson contact can survive the angular symmetrization.
        np.testing.assert_allclose(
            average, np.broadcast_to(average[0], average.shape), atol=3e-13, rtol=0
        )
        u = (2 * np.arange(period) + 1) * pi / period
        alone = exact_harmonic_scalar(toron, period)
        defects = []
        for t in (period // 3 - 1, period // 3, period // 3 + 1):
            phase = np.exp(1j * u * t)
            np.testing.assert_allclose(phase @ average, [0, 0], atol=5e-13)
            defects.append(np.linalg.norm(phase @ alone))
        sequence.append(max(defects))
        print(f"N={period}, separated scalar cancellation verified; unsymmetrized {max(defects):.8g}")
    assert min(sequence) > 1e-5


def continuum_residual(toron, frequency, mass):
    chi, _, probe = source_rows(toron)
    free_spin = (mass * IDENTITY - 1j * frequency * GAMMA[0]) / (mass**2 + frequency**2)
    free = np.kron(np.eye(3), free_spin)
    vertex = sum(np.kron(ad(toron[mu]), GAMMA[mu]) for mu in range(4))
    channel = chi @ vertex @ free @ vertex @ free @ probe
    return np.array([-np.trace(channel), -np.trace(GAMMA[0] @ channel)])


def check_continuum_tensor(toron):
    force = [
        sum(np.cross(toron[mu], np.cross(toron[mu], toron[nu])) for mu in range(4))
        for nu in range(4)
    ]
    k = sum(np.dot(value, value) for value in force) / 12
    for mass in (0.0, 0.8, -1.3):
        frequency = pi
        averaged = np.mean([
            continuum_residual(toron[list(perm)] * np.array(sign)[:, None], frequency, mass)
            for perm in permutations(range(4)) for sign in product((-1, 1), repeat=4)
        ], axis=0)
        denominator = (frequency**2 + mass**2)**2
        exact = -24 * k * np.array([
            (frequency**2 + 2 * mass**2) / denominator,
            1j * frequency * mass / denominator,
        ])
        np.testing.assert_allclose(averaged, exact, rtol=2e-13, atol=5e-13)
        print(f"Continuum harmonic residual at z={mass:g}: {averaged}")


if __name__ == "__main__":
    X = np.array([[0.2, 0.6, -0.9], [0.8, -0.3, 0.1],
                  [-0.5, 0.7, 0.4], [-0.7, -0.1, 0.5]])
    check_harmonic_cancellation(X)
    check_continuum_tensor(X)
