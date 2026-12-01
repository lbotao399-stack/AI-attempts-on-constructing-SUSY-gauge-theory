from itertools import combinations, permutations, product
from math import pi
from pathlib import Path
import runpy

import numpy as np


basis = runpy.run_path(str(Path(__file__).with_name("verify_toron_scalar_cancellation.py")))
GAMMA = basis["GAMMA"]
IDENTITY = basis["IDENTITY"]
PLANES = basis["PLANES"]
GAMMA_PLANES = basis["GAMMA_PLANES"]
ad = basis["ad"]
source_rows = basis["source_rows"]


def traces(matrix):
    return np.array([np.trace(matrix), np.trace(GAMMA[0] @ matrix)])


def spin_kernel(z, frequency):
    return (z * IDENTITY - 1j * frequency * GAMMA[0]) / (z**2 + frequency**2)


def spin_tensor(free):
    return sum(
        (GAMMA[beta] @ free @ GAMMA[alpha] - GAMMA[alpha] @ free @ GAMMA[beta])
        @ free @ matrix for (alpha, beta), matrix in zip(PLANES, GAMMA_PLANES)
    )


def missing_flat_mode(p, z, frequency):
    free = np.linalg.inv(
        z * IDENTITY + 1j * frequency * GAMMA[0]
        - 1j * sum(value * matrix for value, matrix in zip(p, GAMMA))
    )
    residue = sum(
        -1j * (p[alpha] * GAMMA[beta] - p[beta] * GAMMA[alpha]) @ free @ plane
        for (alpha, beta), plane in zip(PLANES, GAMMA_PLANES)
    )
    return -traces(residue)


def check_flat_mode(z, frequency):
    radius = 1e-4
    trace = sum(
        missing_flat_mode(sign * radius * direction, z, frequency)
        for direction in np.eye(4) for sign in (-1, 1)
    ) / (4 * radius**2)
    expected = -traces(spin_tensor(spin_kernel(z, frequency))) / 2
    np.testing.assert_allclose(trace, expected, rtol=4e-8, atol=3e-8)


def pauli_term(X, z, frequency):
    chi, electric, probe = source_rows(X)
    free = np.kron(np.eye(3), spin_kernel(z, frequency))
    clover = sum(
        np.kron(ad(np.cross(X[mu], X[nu])), spin)
        for (mu, nu), spin in zip(PLANES, GAMMA_PLANES)
    )
    inserted = -free @ clover @ free / 2
    full = -traces(chi @ inserted @ probe)
    part = -traces(electric @ inserted @ probe)
    return np.array([full[0], part[0], full[1], part[1]])


def check_pauli(X, z, frequency):
    moment = np.mean([np.linalg.det(X[list(indices)])**2
                      for indices in combinations(range(4), 3)])
    observed = np.mean([
        pauli_term(X[list(perm)] * np.array(signs)[:, None], z, frequency)
        for perm in permutations(range(4)) for signs in product((-1, 1), repeat=4)
    ], axis=0)
    denominator = z*z + frequency*frequency
    a = z / denominator
    b = -1j * frequency / denominator
    expected = moment * np.array([48*a*a, 24*a*a, 0, -24*a*b])
    np.testing.assert_allclose(observed, expected, rtol=2e-12, atol=2e-13)
    return observed


def quartic(X):
    return sum(np.linalg.norm(np.cross(X[mu], X[nu]))**2 for mu, nu in PLANES)


def check_laplacian(X):
    delta = 2**-10
    laplacian = 0
    for vector in np.eye(12):
        shift = delta * vector.reshape(4, 3)
        laplacian += (quartic(X+shift) + quartic(X-shift) - 2*quartic(X)) / delta**2
    np.testing.assert_allclose(laplacian, 12*np.linalg.norm(X)**2, rtol=3e-9)


if __name__ == "__main__":
    X = np.array([[0.2, 0.6, -0.9], [0.8, -0.3, 0.1],
                  [-0.5, 0.7, 0.4], [-0.7, -0.1, 0.5]])
    check_laplacian(X)
    for z in (0, 0.8, -1.3):
        check_flat_mode(z, pi)
        pauli = check_pauli(X, z, pi)
        print(f"z={z:g}: missing flat mode tensor and Pauli trace {pauli}")
