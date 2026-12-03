"""Independent finite temporal Fourier sums for the held-out Wilson Ward reading."""

from fractions import Fraction as Q

import numpy as np
import sympy as sp

from verify_ward import PLANES, continuum_coefficients, finite_channels, grid_orbits, trace_tensor


def exact_coefficients():
    # Ordered limiting second projections, with the unscaled zero-momentum weights.
    weight, insertion, zeta = sp.symbols("weight insertion zeta", positive=True)
    full_shift = insertion / (9 + weight)
    for harmonic, sign in ((12, 1), (6, -1)):
        c = harmonic + weight
        s = -zeta * c - insertion
        assert sp.cancel(s + (zeta + full_shift) * c - sign * 3 * full_shift) == 0

    # First two nonzero orders of the Wilson mass shell. q2 is spatial momentum squared.
    step, z, q2 = sp.symbols("step z q2")
    b = 1 + z * step + q2 * step**2 / 2
    pole = sp.series(((b-1)**2 + q2 * step**2) / b, step, 0, 4).removeO()
    assert sp.expand(pole - (q2 + z**2)*step**2 + z**3*step**3) == 0
    scalar = sp.series((b-1-pole/2)/step, step, 0, 2).removeO()
    assert sp.expand(scalar - z + z**2*step/2) == 0


def projected_rows(period, mass, tensor):
    """Return N^4 c/g^2 and N^5 (tau,s)/g^2 after the fixed-period g -> 0 limit.

    Use real Matsubara frequencies for every time sum and cubic spatial orbits.
    Indices of the output are electric/magnetic/full, field, trace respectively.
    """
    spatial_modes, weights = grid_orbits(period)
    clocks = period // 3 + np.array([-1, 0, 1])
    periodic = 2 * np.pi * np.arange(period) / period
    thermal = periodic + np.pi / period
    gauge_phases = np.exp(1j * np.outer(clocks, periodic)) / period
    spin_phases = np.exp(1j * np.outer(clocks, thermal)) / period
    summed = np.zeros((3, 5, 6, 6), dtype=complex)
    for start in range(0, len(weights), 24):
        spatial = spatial_modes[start:start+24]
        multiplicities = weights[start:start+24]
        count = len(spatial)
        momenta = np.empty((count, period, 4))
        momenta[:, :, 0] = periodic
        momenta[:, :, 1:] = spatial[:, None, :]
        sine, cosine = 2*np.sin(momenta/2), np.cos(momenta/2)
        curl = np.zeros((count, period, 6, 4))
        for plane, (i, j) in enumerate(PLANES):
            factors = cosine[:, :, i] * cosine[:, :, j]
            curl[:, :, plane, j] = factors * sine[:, :, i]
            curl[:, :, plane, i] = -factors * sine[:, :, j]
        denominator = np.sum(sine**2, axis=2)
        if start == 0:
            denominator[0, 0] = 1  # The curl of this omitted zero mode is zero.
        covariance = 3 * (curl @ curl.swapaxes(2, 3)) / denominator[:, :, None, None]
        gauge = np.einsum("tp,kpij->tkij", gauge_phases, covariance, optimize=True)
        if start == 0:
            gauge[:, 0] += np.eye(6) / period  # Compact constant-curvature covariance.

        b = 1 + mass + np.sum(1 - np.cos(spatial), axis=1)
        spatial_sine = np.sin(spatial)
        spin = np.empty((count, period, 5), dtype=complex)
        spin[:, :, 0] = b[:, None] - np.cos(thermal)
        spin[:, :, 1] = -1j * np.sin(thermal)
        spin[:, :, 2:] = 1j * spatial_sine[:, None, :]
        spin /= np.sum(np.abs(spin)**2, axis=2)[:, :, None]
        propagator = np.einsum("tp,kpj->tkj", spin_phases, spin, optimize=True)
        summed += np.einsum("k,tkij,tkv->tvij", multiplicities, gauge, propagator,
                            optimize=True)
    traces = period * np.einsum("okpvij,tvij->tokp", tensor, summed, optimize=True)
    assert np.max(np.abs(traces.imag)) < 1e-7
    traces = np.concatenate((traces.real, traces.real.sum(axis=1, keepdims=True)), axis=1)
    rows = traces[1].copy()
    rows[:, 1:] = period * (traces[2, :, 1:] - traces[0, :, 1:]) / 2
    return rows


def full_fit(rows):
    c, tau, s = rows[2]
    mass, mixing = np.linalg.solve(np.column_stack((c, tau)), -s)
    electric, magnetic = (probe[2] + mixing * probe[1] + mass * probe[0]
                          for probe in rows[:2])
    np.testing.assert_allclose(electric + magnetic, 0, atol=2e-11)
    return mass, mixing, electric[1]


if __name__ == "__main__":
    exact_coefficients()
    tensor = trace_tensor()
    target = 3 * continuum_coefficients(14)[2]
    critical_errors = []
    for n in (24, 36, 48, 72):
        for z in (Q(1, 2), Q(1), Q(2)):
            rows = projected_rows(n, float(z/n), tensor)
            mass, mixing, residual = full_fit(rows)
            if n == 24 and z == 1:
                # The source evaluator uses temporal pole residues. Its outputs
                # are the scaled minors and N^4 times the Ward mass.
                reference_minor, reference_mass = finite_channels(n, float(z/n), tensor)
                for j, (c, tau, s) in enumerate(rows):
                    matrix = np.column_stack((c, tau))
                    np.testing.assert_allclose(np.linalg.det(matrix), reference_minor[j],
                                               rtol=1e-9)
                    np.testing.assert_allclose(n**3 * np.linalg.solve(matrix, -s)[0],
                                               reference_mass[j], rtol=1e-9)
            pole = n * np.log1p(float(z/n))
            print(f"N={n} z={z}  N^2*(N*mWard-N*log(1+z/N),A,R_E) =",
                  n*n*np.array([mass-pole, mixing, residual]))
        # zeta=0 avoids input rounding at the origin. The zeta-dependent term
        # cancels in the limiting cross-probe residual; test a second ray too.
        errors = []
        for zeta in (0, -300):
            _, _, residual = full_fit(projected_rows(n, zeta/n**4, tensor))
            measured = n**3 * residual
            errors.append(abs(measured/target - 1))
            print(f"N={n} zeta={zeta}  N^8 R_E/g^2 = {measured:.8f}")
        critical_errors.append(max(errors))
    assert all(y < x for x, y in zip(critical_errors, critical_errors[1:]))
    assert critical_errors[-1] < 0.01
    print("Symbolic identities and finite-grid cross-probe checks passed.")
