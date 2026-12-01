from itertools import combinations
from math import comb, pi
from sys import argv

import numpy as np


def spatial_grid(values):
    return np.stack(np.meshgrid(values, values, values, indexing="ij"), axis=-1).reshape(-1, 3)


def continuum_jet(q, s, sign, power, antiperiodic):
    first = np.exp(-q * s)
    second = np.exp(-q * (1 - s))
    winding = np.exp(-q)
    boundary = 1 + antiperiodic * winding
    factor = 2 * q**power * boundary
    values = []
    slopes = []
    for n in range(4):
        left = first * (-q)**n
        right = sign * second * q**n
        value = (left + right) / factor
        slope = (n / q - power / q + antiperiodic * winding / boundary) * value
        slope -= (s * left + (1 - s) * right) / factor
        values.append(value)
        slopes.append(slope)
    return np.array(values), np.array(slopes)


def jet_product(first, second):
    return np.array([
        sum(comb(n, j) * first[j] * second[n - j] for j in range(n + 1))
        for n in range(4)
    ])


def reference_jets(radius, mu, s):
    x = spatial_grid(2 * pi * np.arange(-radius, radius + 1))
    x = x[np.any(x, axis=1)]
    q2 = np.sum(x**2, axis=1)
    q4 = np.sum(x**4, axis=1)
    q6 = np.sum(x**6, axis=1)
    q = np.sqrt(q2)
    omega = (q2**2 + q4) / 8
    scalar_second = -q6 / 48 - q2 * q4 / 12 - q2**3 / 16
    gamma = -(q2**2 + q4) / (24 * q)
    electric_second = q2**2 / 4 + q4 / 12
    magnetic_second = -q2**2 / 4 - 5 * q4 / 12
    gauge, gauge_q = continuum_jet(q, s, 1, 1, -1)
    fermion, fermion_q = continuum_jet(q, s, -1, 1, 1)
    vector, vector_q = continuum_jet(q, s, 1, 0, 1)
    derivative, derivative_q = continuum_jet(q, s, -1, 0, -1)
    derivative, derivative_q = -derivative, -derivative_q
    gauge_second = gamma * gauge_q - q2 * gauge / 6
    fermion_second = 4 * gamma * fermion_q - 2 * q2 * fermion / 3
    vector_second = 4 * gamma * vector_q - q2 * vector / 2
    derivative_second = gamma * derivative_q
    scalar_pair = jet_product(fermion, gauge)
    scalar_pair_second = jet_product(fermion_second, gauge) + jet_product(
        fermion, gauge_second
    )
    vector_pair = jet_product(gauge, vector)
    vector_pair_second = jet_product(gauge_second, vector) + jet_product(
        gauge, vector_second
    )
    mixed_pair = jet_product(derivative, fermion)
    mixed_pair_second = jet_product(derivative_second, fermion) + jet_product(
        derivative, fermion_second
    )
    scalar_electric = np.array([-6 * mu * (1 - 2 * s), 12 * mu, 0, 0])
    vector_electric = np.array([12, 0, 0, 0])
    c1_0 = scalar_electric / 2
    c1_2 = 12 * np.sum(
        (mu + omega) * (magnetic_second - electric_second) * scalar_pair, axis=1
    )
    e1_0 = scalar_electric - 12 * np.sum(
        (mu + omega) * 2 * q2 * scalar_pair, axis=1
    )
    e1_2 = -12 * np.sum(
        (2 * q2 * scalar_second + electric_second * (mu + omega)) * scalar_pair
        + 2 * q2 * (mu + omega) * scalar_pair_second, axis=1
    )
    e2_0 = vector_electric + 12 * np.sum(2 * q2 * (vector_pair - mixed_pair), axis=1)
    e2_2 = 12 * np.sum(
        electric_second * vector_pair + 2 * q2 * vector_pair_second
        - magnetic_second * mixed_pair - 2 * q2 * mixed_pair_second, axis=1
    )
    c2_0 = 2 * e2_0 - vector_electric / 2
    c2_2 = 12 * np.sum(
        (electric_second + magnetic_second) * vector_pair
        + 4 * q2 * vector_pair_second
        - 2 * magnetic_second * mixed_pair - 4 * q2 * mixed_pair_second, axis=1
    )
    return ((c1_0, c1_2), (c2_0, c2_2), (e1_0, e1_2), (e2_0, e2_2))


def ratio_terms(radius, mu, s=1 / 3):
    c1, c2, e1, e2 = reference_jets(radius, mu, s)
    c1_diff, c2_diff, e1_diff, e2_diff = [
        (lead[1], second[1] + lead[3] / 6)
        for lead, second in (c1, c2, e1, e2)
    ]
    denominator_0 = -c2[0][0] * e2_diff[0]
    denominator_2 = -c2[1][0] * e2_diff[0] - c2[0][0] * e2_diff[1]
    numerator_0 = c1_diff[0] * e2_diff[0] - c2_diff[0] * e1_diff[0]
    numerator_2 = (
        c1_diff[1] * e2_diff[0] + c1_diff[0] * e2_diff[1]
        - c2_diff[1] * e1_diff[0] - c2_diff[0] * e1_diff[1]
    )
    leading = numerator_0 / denominator_0
    second = (numerator_2 - leading * denominator_2) / denominator_0
    return leading, second, denominator_0


def energy_f(m, spatial):
    b = 1 + m + np.sum(1 - np.cos(spatial), axis=1)
    sine = np.sin(spatial)
    energy = 2 * np.arcsinh(
        np.sqrt((b - 1)**2 + np.sum(sine**2, axis=1)) / (2 * np.sqrt(b))
    )
    w = 1 - np.cos(spatial)
    scalar = (2 * m + np.sum(w**2, axis=1) + (m + np.sum(w, axis=1))**2) / (2 * b)
    return b, energy, scalar


def exact_channels(N, m, t):
    angles = 2 * pi * np.fft.fftfreq(N)
    spatial = spatial_grid(angles)
    half_cos = np.cos(spatial / 2)**2
    half_sin = 4 * np.sin(spatial / 2)**2
    gauge_q2 = np.sum(half_sin, axis=1)
    e = (1 + gauge_q2 / 4) * np.sum(
        half_cos * (gauge_q2[:, None] - half_sin), axis=1
    )
    bmag = sum(
        half_cos[:, i] * half_cos[:, j] * (half_sin[:, i] + half_sin[:, j])
        for i, j in combinations(range(3), 2)
    )
    gauge_en = 2 * np.arcsinh(np.sqrt(gauge_q2) / 2)
    gauge_left = np.exp(-gauge_en[1:] * t)
    gauge_right = np.exp(-gauge_en[1:] * (N - t))
    gauge_denom = -np.expm1(-N * gauge_en[1:])
    gauge = (gauge_left + gauge_right) / (
        2 * np.sinh(gauge_en[1:]) * gauge_denom
    )
    gauge_diff = (-gauge_left + gauge_right) / (2 * gauge_denom)
    b, fermion_en, scalar = energy_f(m, spatial)
    fermion_left = np.exp(-fermion_en * t)
    fermion_right = np.exp(-fermion_en * (N - t))
    fermion_denom = 2 * b * (1 + np.exp(-N * fermion_en))
    vector = (fermion_left + fermion_right) / fermion_denom
    fermion = np.empty(N**3)
    fermion[1:] = (fermion_left[1:] - fermion_right[1:]) / (
        fermion_denom[1:] * np.sinh(fermion_en[1:])
    )
    fermion[0] = (
        np.sinh(fermion_en[0] * (N / 2 - t))
        / (2 * b[0] * np.sinh(fermion_en[0]) * np.cosh(N * fermion_en[0] / 2))
        if fermion_en[0] > 0 else (N / 2 - t) / (2 * b[0])
    )
    scalar = scalar * fermion
    zero_scalar = -scalar[0] / N
    zero_vector = vector[0] / N
    c1 = zero_scalar + np.sum((bmag[1:] - e[1:]) * gauge * scalar[1:])
    e1 = 2 * zero_scalar - np.sum(e[1:] * gauge * scalar[1:])
    e2 = 2 * zero_vector + np.sum(
        e[1:] * gauge * vector[1:] - bmag[1:] * gauge_diff * fermion[1:]
    )
    c2 = 3 * zero_vector + np.sum(
        (e[1:] + bmag[1:]) * gauge * vector[1:] - 2 * bmag[1:] * gauge_diff * fermion[1:]
    )
    return (12 / N**3) * np.array([c1, c2, e1, e2])


def direct_channels(N, m, t):
    identity = np.eye(2)
    z = np.zeros((2, 2))
    pauli = (
        np.array([[0, 1], [1, 0]]),
        np.array([[0, -1j], [1j, 0]]),
        np.diag([1, -1]),
    )
    gamma = [np.diag([1, 1, -1, -1])]
    gamma.extend(np.block([[z, -1j * p], [1j * p, z]]) for p in pauli)
    spin_basis = [np.kron(identity, identity), *gamma]
    planes = list(combinations(range(4), 2))
    gamma_plane = [gamma[i] @ gamma[j] for i, j in planes]
    traces = np.array([[
        [[-np.trace(mark @ first @ middle @ second) for middle in spin_basis]
         for second in gamma_plane] for first in gamma_plane]
        for mark in (spin_basis[0], gamma[0])
    ])
    angles = 2 * pi * np.fft.fftfreq(N)
    spatial = spatial_grid(angles)
    b = 1 + m + np.sum(1 - np.cos(spatial), axis=1)
    clover = np.zeros((N**3, 6, 6), dtype=complex)
    spin = np.zeros((N**3, 5), dtype=complex)
    for temporal in angles:
        momenta = np.column_stack((np.full(N**3, temporal), spatial))
        hat = 2 * np.sin(momenta / 2)
        cosine = np.cos(momenta / 2)
        length = np.sum(hat**2, axis=1)
        vertices = np.zeros((N**3, 6, 4))
        for index, (i, j) in enumerate(planes):
            vertex = cosine[:, i] * cosine[:, j]
            vertices[:, index, j] = vertex * hat[:, i]
            vertices[:, index, i] = -vertex * hat[:, j]
        clover += np.exp(1j * temporal * t) * np.einsum(
            "xif,xjf,x->xij", vertices, vertices,
            np.divide(1, length, out=np.zeros_like(length), where=length != 0),
        )
    # The compact central saddle adds delta_AB / N to the color-summed
    # spatial zero-mode clover covariance. Undo this replay's common 3/N.
    clover[0] += np.eye(6) / 3
    for temporal in angles + pi / N:
        denominator = (b - np.cos(temporal))**2 + np.sin(temporal)**2 + np.sum(
            np.sin(spatial)**2, axis=1
        )
        components = np.column_stack((
            b - np.cos(temporal), np.full(N**3, -1j * np.sin(temporal)),
            1j * np.sin(spatial),
        ))
        spin += np.exp(1j * temporal * t) * components / denominator[:, None]
    covariance = np.einsum("aijb,xij,xb->a", traces, clover, spin)
    electric = np.einsum("aijb,xij,xb->a", traces[:, :3], clover[:, :3], spin)
    return (3 / N**5) * np.real_if_close(np.concatenate((covariance, electric)))


def exact_ratio(N, mu):
    t = N // 3
    c1, c2, _, _ = exact_channels(N, mu / N**4, t)
    c1_diff, c2_diff, e1_diff, e2_diff = (
        exact_channels(N, mu / N**4, t + 1) - exact_channels(N, mu / N**4, t - 1)
    ) / 2
    denominator = c1 * e1_diff - c2 * e2_diff
    numerator = c1_diff * e2_diff - c2_diff * e1_diff
    return N**4 * numerator / denominator


def massive_continuum(z, s=1 / 3, radius=12):
    x = spatial_grid(2 * pi * np.arange(-radius, radius + 1))
    x = x[np.any(x, axis=1)]
    q2 = np.sum(x**2, axis=1)
    gauge, _ = continuum_jet(np.sqrt(q2), s, 1, 1, -1)
    fermion, _ = continuum_jet(np.sqrt(q2 + z**2), s, -1, 1, 1)
    mixed = 24 * np.sum(q2 * jet_product(gauge, fermion), axis=1)
    if z == 0:
        a = 9 * (1 - 2 * s)
        b = 18
    else:
        energy = abs(z)
        left = np.exp(-energy * s)
        right = np.exp(-energy * (1 - s))
        a = 18 * (left - right) / (energy * (1 + np.exp(-energy)))
        b = 18 * (left + right) / (1 + np.exp(-energy))
    h = -mixed[1]
    r = mixed[2]
    c1 = -z * a / 3
    c2 = b + 2 * h
    e1 = -z * (2 * a / 3 + mixed[0])
    e2 = 2 * b / 3 + h
    derivatives = np.array([
        z * b / 3, -z**2 * a - 2 * r, z * e2, -2 * z**2 * a / 3 - r,
    ])
    d_c1, d_c2, d_e1, d_e2 = derivatives
    determinant = z**2 * a * (h + 4 * b / 9) + (b + 2 * h) * r
    np.testing.assert_allclose(c1 * d_e1 - c2 * d_e2, determinant, rtol=1e-13)
    np.testing.assert_allclose(
        d_c1 * d_e2 - d_c2 * d_e1, z * determinant, rtol=1e-13, atol=1e-13
    )
    return np.array([c1, c2, e1, e2]), derivatives, determinant


def check_mass_window():
    errors = []
    for period in (24, 48, 96):
        maxima = np.zeros(3)
        for z in (-3.0, -1.0, 0.0, 1.0, 3.0):
            mass = z / period
            pole = period * np.log1p(mass)
            time = period // 3
            values = period**4 * exact_channels(period, mass, time)
            derivatives = period**5 * (
                exact_channels(period, mass, time + 1)
                - exact_channels(period, mass, time - 1)
            ) / 2
            target, target_derivatives, determinant = massive_continuum(pole)
            norm = 1 - mass
            c1, c2, _, _ = values
            d_c1, d_c2, d_e1, d_e2 = derivatives
            actual_determinant = c1 * d_e1 - c2 * d_e2
            assert actual_determinant > 0
            actual_ratio = (d_c1 * d_e2 - d_c2 * d_e1) / actual_determinant
            errors_combined = np.concatenate((
                np.abs(values - norm * target),
                np.abs(derivatives - norm * target_derivatives),
            ))
            maxima = np.maximum(maxima, [
                np.max(errors_combined),
                abs(actual_determinant - norm**2 * determinant),
                abs(actual_ratio - pole),
            ])
        errors.append(maxima)
        print(
            f"N={period:3}, full-channel error={maxima[0]:.8g}, "
            f"determinant error={maxima[1]:.8g}, mass-pole error={maxima[2]:.8g}"
        )
    assert np.all(np.array(errors[1:]) < np.array(errors[:-1]) / 3.5)


def check_next_coefficient():
    for period in (12, 15):
        for step in (-1, 0, 1):
            m = -30 / period**4
            t = period // 3 + step
            direct = direct_channels(period, m, t)
            closed = exact_channels(period, m, t)
            np.testing.assert_allclose(direct, closed, atol=2e-14, rtol=2e-8)
    print("Exact clover temporal channels agree with direct gauge and gluino Fourier sums.")
    for radius in (7, 10, 14):
        beta = ratio_terms(radius, 0)[0]
        root_second = -ratio_terms(radius, -beta)[1]
        print(f"radius={radius:2}, beta={beta:.12g}, root N^-6 coefficient={root_second:.12g}")
    denominator = ratio_terms(14, -beta)[2]
    print(f"scaled leading denominator={denominator:.12g}")
    errors = []
    for period in (36, 48, 72, 96):
        exact = exact_ratio(period, -beta)
        recovered = -period**2 * exact
        errors.append(abs(recovered - root_second))
        print(f"N={period:3}, recovered root N^-6 coefficient={recovered:.12g}, error={errors[-1]:.3g}")
    assert np.all(np.diff(errors) < 0)


if __name__ == "__main__":
    if argv[1:] == ["--mass-window"]:
        check_mass_window()
    else:
        check_next_coefficient()
