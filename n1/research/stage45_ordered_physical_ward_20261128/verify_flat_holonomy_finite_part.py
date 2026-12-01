from itertools import combinations, product

import numpy as np


PLANES = list(combinations(range(4), 2))


def charged_coarea(period, twist):
    sites = list(product(range(period), repeat=4))
    coordinates = {site: i for i, site in enumerate(sites)}
    volume = len(sites)
    gradients = []
    for mu in range(4):
        shift = np.zeros((volume, volume), dtype=complex)
        for i, site in enumerate(sites):
            neighbor = list(site)
            neighbor[mu] = (neighbor[mu] + 1) % period
            shift[i, coordinates[tuple(neighbor)]] = np.exp(1j * twist[mu] / period)
        gradients.append(shift - np.eye(volume))
    gradient = np.vstack(gradients)
    curl_rows = []
    for mu, nu in PLANES:
        row = [np.zeros_like(gradients[0]) for _ in range(4)]
        row[nu] = gradients[mu]
        row[mu] = -gradients[nu]
        curl_rows.append(np.hstack(row))
    curl = np.vstack(curl_rows)
    gradient_squared = np.linalg.eigvalsh(gradient.conj().T @ gradient)
    curl_squared = np.linalg.eigvalsh(curl.conj().T @ curl)
    normal = curl_squared[curl_squared > 1e-9]
    assert normal.size == 3 * volume
    direct = np.log(gradient_squared).sum() - np.log(normal).sum()
    shifted = (2 * np.pi * np.array(sites) + twist) / period
    laplace = np.sum(4 * np.sin(shifted / 2)**2, axis=1)
    spectral = -2 * np.log(laplace).sum()
    np.testing.assert_allclose(direct, spectral, rtol=1e-12, atol=1e-11)


def temporal_factor(period, energy, phase, t):
    momenta = (2 * np.pi * np.arange(period) + phase) / period
    scalar = 2 * (np.cosh(energy) - np.cos(momenta))
    product_direct = np.prod(scalar)
    winding = np.exp(-period * energy)
    factor = 1 - 2 * np.cos(phase) * winding + winding**2
    product_spectral = np.exp(period * energy) * factor
    np.testing.assert_allclose(product_direct, product_spectral, rtol=2e-11)
    cleared_direct = factor * np.mean(np.exp(1j * momenta * t) / scalar)
    omega = np.exp(1j * phase)
    if energy == 0:
        cleared_spectral = (period - t) + omega * t
    else:
        cleared_spectral = winding * (
            np.sinh(energy * (period - t)) + omega * np.sinh(energy * t)
        ) / np.sinh(energy)
    np.testing.assert_allclose(cleared_direct, cleared_spectral, rtol=2e-10)


def gamma_matrices():
    zero = np.zeros((2, 2))
    pauli = (
        np.array([[0, 1], [1, 0]]),
        np.array([[0, -1j], [1j, 0]]),
        np.diag([1, -1]),
    )
    return [np.diag([1, 1, -1, -1]), *(
        np.block([[zero, -1j * matrix], [1j * matrix, zero]]) for matrix in pauli
    )]


def continuum_scalar(energy, twist, s):
    winding = np.exp(-energy)
    forward = np.exp(-energy * s) / (1 - twist.conjugate() * winding)
    backward = twist * np.exp(-energy * (1 - s)) / (1 - twist * winding)
    return np.array([
        (forward * (-energy)**n + backward * energy**n) / (2 * energy)
        for n in range(4)
    ])


def continuum_pair_residual(spatial, gauge_phase, mass, s=1 / 3):
    gamma = gamma_matrices()
    spin_planes = [gamma[mu] @ gamma[nu] for mu, nu in PLANES]
    gauge_twist = np.exp(1j * gauge_phase)
    fermion_twist = -gauge_twist.conjugate()
    gauge = continuum_scalar(np.linalg.norm(spatial), gauge_twist, s)
    fermion = continuum_scalar(np.sqrt(np.sum(spatial**2) + mass**2), fermion_twist, s)
    spatial_slash = sum(1j * k * matrix for k, matrix in zip(spatial, gamma[1:]))
    propagated = [(mass * np.eye(4) + spatial_slash) * fermion[n] - gamma[0] * fermion[n + 1]
                  for n in range(2)]

    def derivative(i, j, time_order):
        for direction in (i, j):
            if direction == 0:
                time_order += 1
        factors = [1j * spatial[direction - 1] for direction in (i, j) if direction != 0]
        return gauge[time_order] * np.prod(factors)

    def clover(mu, nu, rho, sigma, time_order):
        result = 0j
        if nu == sigma:
            result -= derivative(mu, rho, time_order)
        if nu == rho:
            result += derivative(mu, sigma, time_order)
        if mu == sigma:
            result += derivative(nu, rho, time_order)
        if mu == rho:
            result -= derivative(nu, sigma, time_order)
        return result

    residual = np.zeros((4, 4), dtype=complex)
    for first, (mu, nu) in enumerate(PLANES):
        for second, (rho, sigma) in enumerate(PLANES):
            f = clover(mu, nu, rho, sigma, 0)
            df = clover(mu, nu, rho, sigma, 1)
            residual += spin_planes[first] @ (
                df * gamma[0] @ propagated[0]
                + f * gamma[0] @ propagated[1]
                + mass * f * propagated[0]
            ) @ spin_planes[second]
    np.testing.assert_allclose(residual, np.zeros_like(residual), atol=6e-12)


def lattice_pair_observables(period, spatial, gauge_phase, mass, t):
    gamma = gamma_matrices()
    spin_planes = [gamma[mu] @ gamma[nu] for mu, nu in PLANES]
    gauge_times = (2 * np.pi * np.arange(period) + gauge_phase) / period
    gauge_p = np.column_stack((gauge_times, np.tile(spatial / period, (period, 1))))
    hat = 2 * np.sin(gauge_p / 2)
    cosines = np.cos(gauge_p / 2)
    curls = np.zeros((period, 6, 4))
    for index, (mu, nu) in enumerate(PLANES):
        common = cosines[:, mu] * cosines[:, nu]
        curls[:, index, nu] = common * hat[:, mu]
        curls[:, index, mu] = -common * hat[:, nu]
    covariance = np.einsum(
        "p,piq,pjq->ij", np.exp(1j * gauge_times * t)
        / np.sum(hat**2, axis=1), curls, curls,
    ) / period
    fermion_times = (2 * np.pi * np.arange(period) + np.pi - gauge_phase) / period
    fermion_p = np.column_stack((fermion_times, np.tile(-spatial / period, (period, 1))))
    scalar = mass + np.sum(1 - np.cos(fermion_p), axis=1)
    sines = np.sin(fermion_p)
    propagator = np.zeros((4, 4), dtype=complex)
    for index, angle in enumerate(fermion_times):
        numerator = scalar[index] * np.eye(4)
        numerator = numerator - 1j * sum(
            value * matrix for value, matrix in zip(sines[index], gamma)
        )
        denominator = scalar[index]**2 + np.sum(sines[index]**2)
        propagator += np.exp(1j * angle * t) * numerator / denominator
    propagator /= period

    spinor = np.zeros((4, 4), dtype=complex)
    current = np.zeros((4, 4), dtype=complex)
    for first, left in enumerate(spin_planes):
        for second, right in enumerate(spin_planes):
            coefficient = period * covariance[first, second]
            spinor += coefficient * left @ propagator @ right
            current += coefficient * left @ gamma[0] @ propagator @ right
    return spinor, current


def lattice_pair_residual(period, spatial, gauge_phase, scaled_mass):
    t = period // 3
    mass = scaled_mass / period
    chi, _ = lattice_pair_observables(period, spatial, gauge_phase, mass, t)
    _, after = lattice_pair_observables(period, spatial, gauge_phase, mass, t + 1)
    _, before = lattice_pair_observables(period, spatial, gauge_phase, mass, t - 1)
    return period * (after - before) / 2 + period * np.log1p(mass) * chi


def check_lattice_mode_comparison():
    direction = np.array([0.71, -0.32, 0.54, 0.33])
    values = []
    for period in (24, 48, 96):
        generic = lattice_pair_residual(period, np.array([1.2, -0.8, 0.4]), 0.7, -1.2)
        radial = [
            lattice_pair_residual(period, radius * direction[1:], radius * direction[0], 0.7)
            for radius in (0.05, 0.15)
        ]
        values.append([np.linalg.norm(generic), np.linalg.norm(radial[1] - radial[0])])
        print(f"N={period}, lattice Ward residual and central radial increment {values[-1]}")
    assert np.all(np.array(values[1:]) < np.array(values[:-1]) / 3.3)


if __name__ == "__main__":
    for period in (2, 3):
        for twist in (np.array([0.22, -0.71, 0.35, 0.99]),
                      np.array([2.13, 0.0, -0.11, 1.45])):
            charged_coarea(period, twist)
    for energy, phase in ((0.4, 0.2), (0.0, 0.8), (0.02, 3.12)):
        temporal_factor(12, energy, phase, 4)
    for spatial, phase, mass in (
        (np.array([0.2, -0.7, 0.1]), 0.6, 0.0),
        (np.array([0.2, -0.7, 2.1]), -2.5, -2.0),
        (np.array([0.002, 0.001, 0.0]), np.pi, 0.0003),
        (np.array([2.2, -0.9, 0.7]), 2.9, 3.2),
    ):
        continuum_pair_residual(spatial, phase, mass)
    check_lattice_mode_comparison()
    print("Charged coarea, cleared temporal kernels and the complete modewise Ward identity passed.")
