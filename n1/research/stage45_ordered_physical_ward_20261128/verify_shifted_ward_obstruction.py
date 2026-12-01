"""Replay exact Fourier zero modes, SU(2) chords, and twisted transfer kernels."""

import numpy as np


def clifford():
    zero = np.zeros((2, 2))
    pauli = (
        np.array([[0, 1], [1, 0]]),
        np.array([[0, -1j], [1j, 0]]),
        np.diag([1, -1]),
    )
    return np.array([
        np.diag([1, 1, -1, -1]),
        *(np.block([[zero, -1j * sigma], [1j * sigma, zero]]) for sigma in pauli),
    ])


GAMMA = clifford()
SPIN_ID = np.eye(4)
COLOR_ID = np.eye(3)


def adjoint_rotation(axis, angle):
    unit = COLOR_ID[axis]
    cross = np.cross(unit, COLOR_ID).transpose()
    return (
        np.cos(angle) * COLOR_ID
        + (1 - np.cos(angle)) * np.outer(unit, unit)
        + np.sin(angle) * cross
    )


def wilson_block(mass, momentum, rotations):
    block = (mass + 4) * np.eye(12, dtype=complex)
    for angle, rotation, gamma in zip(momentum, rotations, GAMMA):
        forward = np.exp(1j * angle) * rotation
        block -= (
            np.kron(forward, SPIN_ID - gamma)
            + np.kron(forward.conjugate().transpose(), SPIN_ID + gamma)
        ) / 2
    return block


def quaternion_product(first, second):
    a, b = first[0], second[0]
    x, y = first[1:], second[1:]
    return np.r_[a * b - x @ y, a * y + b * x + np.cross(x, y)]


def quaternion_inverse(first):
    return np.r_[first[0], -first[1:]]


def quaternion_link(axis, angle):
    return np.r_[np.cos(angle / 2), np.sin(angle / 2) * COLOR_ID[axis]]


def wilson_plaquette(*oriented_links):
    result = np.array([1.0, 0.0, 0.0, 0.0])
    for link in oriented_links:
        result = quaternion_product(result, link)
    return result


def clover_pair(first, second):
    first_inv = quaternion_inverse(first)
    second_inv = quaternion_inverse(second)
    leaves = np.asarray([
        wilson_plaquette(first, second, first_inv, second_inv),
        wilson_plaquette(second, first_inv, second_inv, first),
        wilson_plaquette(first_inv, second_inv, first, second),
        wilson_plaquette(second_inv, first, second, first_inv),
    ])
    return leaves[:, 1:].mean(axis=0)


def verify_background(period, z):
    mass = -0.6514025 / np.log(period) + z / period
    eta = np.pi / period
    phase = 1 - mass
    assert phase > 1
    for epsilon in (0, 1e-5, -1e-5):
        u = -mass + epsilon
        theta = np.arccos(1 - u)
        rotations = (
            adjoint_rotation(2, eta),
            adjoint_rotation(0, theta),
            adjoint_rotation(1, theta),
            COLOR_ID,
        )
        for sign in (1, -1):
            color = np.array([1, sign * 1j, 0]) / np.sqrt(2)
            spin = (SPIN_ID - sign * 1j * GAMMA[1] @ GAMMA[2]) / 2
            np.testing.assert_allclose(spin @ spin, spin, atol=1e-14)
            np.testing.assert_allclose(np.trace(spin), 2, atol=1e-14)
            candidate = np.kron(color[:, None], spin)
            momentum = (sign * eta, 0, 0, 0)
            block = wilson_block(mass, momentum, rotations)
            np.testing.assert_allclose(block @ candidate, epsilon * candidate, atol=3e-15)
            eigenvalues = np.linalg.eigvals(block)
            assert np.count_nonzero(np.abs(eigenvalues - epsilon) < 2e-14) >= 2

        temporal = quaternion_link(2, eta)
        spatial_one = quaternion_link(0, theta)
        spatial_two = quaternion_link(1, theta)
        pairings = (
            (temporal, spatial_one), (temporal, spatial_two), (spatial_one, spatial_two)
        )
        exact_chords = [2 * np.sin(theta / 2) * np.sin(eta / 2)] * 2 + [u]
        for (first, second), correct in zip(pairings, exact_chords):
            plaq = wilson_plaquette(
                first, second, quaternion_inverse(first), quaternion_inverse(second)
            )
            chord = np.linalg.norm(plaq - np.array([1, 0, 0, 0]))
            np.testing.assert_allclose(chord, correct, rtol=3e-14, atol=5e-16)
        expected_clover = np.array([0, 0, np.sin(theta)**2 / 2])
        np.testing.assert_allclose(clover_pair(spatial_one, spatial_two), expected_clover,
                                   rtol=2e-14, atol=3e-16)


def scalar_transfer(period, time, energy, omega):
    winding = np.exp(-period * energy)
    return (
        np.exp(-time * energy) / (1 - omega.conjugate() * winding)
        + omega * np.exp(-(period - time) * energy) / (1 - omega * winding)
    ) / (2 * np.sinh(energy))


def fermion_transfer(period, time, spatial, angle, mass):
    sine = np.sin(spatial)
    b = 1 + mass + np.sum(1 - np.cos(spatial))
    energy = 2 * np.arcsinh(np.hypot(b - 1, np.linalg.norm(sine)) / (2 * np.sqrt(b)))
    omega = -np.exp(1j * angle)
    scalar = scalar_transfer(period, time, energy, omega)
    numerator = (b - np.cosh(energy)) * SPIN_ID
    numerator = numerator - 1j * np.einsum("i,iab->ab", sine, GAMMA[1:])
    derivative = (
        scalar_transfer(period, time + 1, energy, omega)
        - scalar_transfer(period, time - 1, energy, omega)
    ) / 2
    return (scalar * numerator - derivative * GAMMA[0]) / b


def fermion_direct(period, time, spatial, angle, mass):
    p0 = (2 * np.pi * np.arange(period) + np.pi + angle) / period
    momenta = np.column_stack((p0, np.tile(spatial, (period, 1))))
    sine = np.sin(momenta)
    scalar = mass + np.sum(1 - np.cos(momenta), axis=1)
    numerator = scalar[:, None, None] * SPIN_ID
    numerator = numerator - 1j * np.einsum("pi,iab->pab", sine, GAMMA)
    denominator = scalar**2 + np.sum(sine**2, axis=1)
    return np.einsum("p,pab->ab", np.exp(1j * p0 * time) / denominator, numerator) / period


def verify_transfer():
    spatial_twists = (
        np.zeros(3), np.array([0.02, -0.03, 0.04]),
        np.array([np.pi, -2.1, 1.5]), np.array([2 * np.pi + 0.2, -0.1, -0.5]),
    )
    temporal_twists = (0, 0.0001, -0.5, 2.1, np.pi)
    for period in (27, 81, 243):
        norms = []
        mass = -0.6514025 / np.log(period)
        for spatial_twist in spatial_twists:
            spatial = spatial_twist / period
            for temporal_twist in temporal_twists:
                for test_mass in (mass, -mass):
                    time = period // 3
                    direct = fermion_direct(period, time, spatial, temporal_twist, test_mass)
                    transfer = fermion_transfer(period, time, spatial, temporal_twist, test_mass)
                    np.testing.assert_allclose(direct, transfer, rtol=1e-8, atol=9e-15)
                    norms.append(np.linalg.norm(transfer))
        print(f"N={period:3d} N|b|={period * abs(mass):6.2f} "
              f"max twisted fermion norm={max(norms):.4e}")


if __name__ == "__main__":
    for period in (27, 81, 243, 729):
        for z in (-1.4, 0, 1.4):
            verify_background(period, z)
    print("Checked paired AP Wilson zeros, four eigenvalue shifts, all nonzero chords, "
          "and the complete nonzero 12-clover.")
    verify_transfer()
    print("Checked winding inverse against direct Fourier sums across both mass signs.")
