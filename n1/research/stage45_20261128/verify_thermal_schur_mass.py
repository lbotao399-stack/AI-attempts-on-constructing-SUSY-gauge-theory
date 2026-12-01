"""Exact quadrature enclosures and a finite thermal Wilson Schur replay."""

from fractions import Fraction
from itertools import product
from math import comb, factorial, pi

import numpy as np
import scipy.linalg as la


def arctangent_bounds(denominator, terms):
    values = [Fraction((-1) ** j, (2 * j + 1) * denominator ** (2 * j + 1))
              for j in range(terms + 1)]
    a, b = sum(values[:-1]), sum(values)
    return min(a, b), max(a, b)


def fixed_point_sines(count, scale):
    lower5, upper5 = arctangent_bounds(5, 22)
    lower239, upper239 = arctangent_bounds(239, 22)
    pi_lower = 16 * lower5 - 4 * upper239
    pi_upper = 16 * upper5 - 4 * lower239
    assert Fraction(3) < pi_lower < pi_upper < Fraction(22, 7)
    lower = []
    upper = []
    for j in range(count + 1):
        lo = pi_lower * j / count
        hi = pi_upper * j / count
        cos_lower = cos_upper = Fraction(1)
        for degree in range(1, 16):
            term_lower = lo ** (2 * degree) / factorial(2 * degree)
            term_upper = hi ** (2 * degree) / factorial(2 * degree)
            if degree % 2:
                cos_lower -= term_upper
                cos_upper -= term_lower
            else:
                cos_lower += term_lower
                cos_upper += term_upper
        cos_upper += hi ** 32 / factorial(32)
        sine_lower = (1 - cos_upper) * scale / 2
        sine_upper = (1 - cos_lower) * scale / 2
        lower.append(max(0, sine_lower.numerator // sine_lower.denominator))
        upper.append(min(scale, -(-sine_upper.numerator // sine_upper.denominator)))
    return np.array(lower, dtype=np.int64), np.array(upper, dtype=np.int64)


def corner_sum(coordinates, scale, inverse_scale, upper):
    a = coordinates[:, None, None]
    b = coordinates[None, :, None]
    c = coordinates[None, None, :]
    sum3 = a + b + c
    pairs3 = a * b + a * c + b * c
    numerator = scale * scale * inverse_scale
    total = 0
    for d in coordinates:
        denominator = 4 * (scale * (sum3 + d) + 2 * (pairs3 + d * sum3))
        nonzero = denominator != 0
        selected = denominator[nonzero]
        if upper:
            numerators = numerator + selected - 1
        else:
            numerators = numerator
        summands = numerators // selected
        assert summands.max(initial=0) * summands.size < 2**63
        total += int(np.sum(summands))
    return Fraction(total, len(coordinates)**4 * inverse_scale)


def return_walk_green_bounds(cutoff):
    weights = [[comb(k, j)**2 for j in range(k + 1)] for k in range(cutoff + 1)]
    counts = [1] * (cutoff + 1)
    for _ in range(3):
        counts = [sum(weight * counts[k - j] for j, weight in enumerate(row))
                  for k, row in enumerate(weights)]
    lower = sum(Fraction(comb(2 * k, k) * count, 8**(2 * k + 1))
                for k, count in enumerate(counts))
    return lower, lower + Fraction(22, 7)**2 / (64 * cutoff)


def exact_integral_brackets():
    count = 96
    scale = inverse_scale = 1 << 20
    low, high = fixed_point_sines(count, scale)
    w_lower = corner_sum(high[1:], scale, inverse_scale, upper=False)
    origin = Fraction(22, 7)**2 / (16 * count**2)
    w_upper = corner_sum(low[:-1], scale, inverse_scale, upper=True) + origin
    g_lower, g_upper = return_walk_green_bounds(512)
    mass_lower = 2 * g_lower + 4 * w_lower
    mass_upper = 2 * g_upper + 4 * w_upper
    assert Fraction("0.640") < mass_lower < mass_upper < Fraction("0.665")
    kinetic_lower, kinetic_upper = 4 * w_lower - g_upper, 4 * w_upper - g_lower
    assert Fraction("0.175") < kinetic_lower < kinetic_upper < Fraction("0.200")
    print(f"Rational enclosures displayed in decimals: G0 in ({float(g_lower):.9f}, "
          f"{float(g_upper):.9f}), IW in ({float(w_lower):.9f}, {float(w_upper):.9f})")
    print(f"Mass in ({float(mass_lower):.9f}, {float(mass_upper):.9f}); "
          f"kinetic gain in ({float(kinetic_lower):.9f}, {float(kinetic_upper):.9f})")


def midpoint_approximation():
    count = 64
    values = np.sin(pi * (np.arange(count) + 0.5) / (2 * count)) ** 2
    a = values[:, None, None]
    b = values[None, :, None]
    c = values[None, None, :]
    sum3 = a + b + c
    pairs3 = a * b + a * c + b * c
    green_sum = wilson_sum = 0.0
    for d in values:
        energy = sum3 + d
        green_sum += np.sum(1 / (4 * energy))
        wilson_sum += np.sum(1 / (4 * (energy + 2 * (pairs3 + d * sum3))))
    green = green_sum / count**4
    mass = 2 * green + 4 * wilson_sum / count**4
    print(f"Midpoint approximation at M={count}: tadpole = {3 * green:.7f}, "
          f"kinetic gain = {mass - 3 * green:.7f}, mass = {mass:.7f}")

def gamma_matrices():
    pauli = [
        np.array([[0, 1], [1, 0]]),
        np.array([[0, -1j], [1j, 0]]),
        np.diag([1, -1]),
    ]
    matrices = [np.kron(pauli[0], p) for p in pauli]
    matrices += [np.kron(pauli[1], np.eye(2))]
    for i, a in enumerate(matrices):
        for j, b in enumerate(matrices):
            np.testing.assert_allclose(a @ b + b @ a, 2 * (i == j) * np.eye(4))
    return matrices


def transverse_gaussian(n):
    rng = np.random.default_rng(51239)
    axes = (0, 1, 2, 3)
    noise = rng.normal(size=(n,) * 4 + (4, 3))
    fourier = np.fft.fftn(noise, axes=axes, norm="ortho")
    midpoint = np.zeros_like(fourier)
    frequencies = 2 * pi * np.fft.fftfreq(n)
    for idx in product(range(n), repeat=4):
        q = frequencies[list(idx)]
        k = 2 * np.sin(q / 2)
        norm = k @ k
        if norm:
            phase = np.exp(0.5j * q)
            projection = np.eye(4) - np.outer(k, k) / norm
            midpoint[idx] = projection @ (fourier[idx] / phase[:, None]) / np.sqrt(norm)
            np.testing.assert_allclose(k @ midpoint[idx], 0, atol=2e-15)
    for idx in product(range(n), repeat=4):
        q = frequencies[list(idx)]
        fourier[idx] = midpoint[idx] * np.exp(0.5j * q[:, None])
    values = np.fft.ifftn(fourier, axes=axes, norm="ortho")
    np.testing.assert_allclose(values.imag, 0, atol=2e-15)
    return values.real, midpoint, frequencies


def cross(a):
    x, y, z = a
    return np.array([[0, -z, y], [z, 0, -x], [-y, x, 0]])


def build_operators(n, sites, matrices, gauge, g, alpha):
    volume = len(sites)
    size = 12 * volume
    positions = {site: i for i, site in enumerate(sites)}
    identity = np.eye(4)
    d = np.eye(size, dtype=complex) * (4 - alpha * g * g)
    d0 = np.eye(size, dtype=complex) * 4
    d1 = np.zeros_like(d)
    d2 = np.zeros_like(d)
    for i, site in enumerate(sites):
        for mu, gamma in enumerate(matrices):
            neighbor = list(site)
            neighbor[mu] = (neighbor[mu] + 1) % n
            j = positions[tuple(neighbor)]
            sign = -1 if mu == 3 and site[3] == n - 1 else 1
            a = gauge[site + (mu,)]
            l = cross(a)
            l2 = l @ l
            h = np.linalg.norm(a)
            r = np.eye(3) + np.sin(g*h)/h * l + (1-np.cos(g*h))/(h*h) * l2
            row = slice(12 * i, 12 * (i + 1))
            col = slice(12 * j, 12 * (j + 1))
            for matrix, forward, backward in (
                (d, r, r.T), (d0, np.eye(3), np.eye(3)),
                (d1, l, -l), (d2, l2 / 2, l2 / 2),
            ):
                matrix[row, col] -= sign / 2 * np.kron(forward, identity - gamma)
                matrix[col, row] -= sign / 2 * np.kron(backward, identity + gamma)
    return d, d0, d1, d2


def wave(p, sites):
    phased = np.exp(1j * (np.asarray(sites) @ p)) / np.sqrt(len(sites))
    return np.kron(phased[:, None], np.eye(12))


def fft_vertex(p, q, field, gammas, volume):
    matrix = np.zeros((12, 12), dtype=complex)
    for mu, gamma in enumerate(gammas):
        theta = p[mu] + q[mu] / 2
        vertex = np.cos(theta) * gamma - 1j * np.sin(theta) * np.eye(4)
        matrix += np.kron(cross(field[mu]), vertex)
    return matrix / np.sqrt(volume)


def hermitian(matrix):
    return (matrix + matrix.conj().T) / 2


def replay_thermal_schur():
    n = 3
    sites = list(product(range(n), repeat=4))
    gammas = gamma_matrices()
    gauge, midpoint, frequencies = transverse_gaussian(n)
    p_plus = np.array([0.0, 0.0, 0.0, pi / n])
    p_minus = -p_plus
    low = np.column_stack((wave(p_plus, sites), wave(p_minus, sites)))
    alpha = 0.64
    d, d0, d1, d2 = build_operators(n, sites, gammas, gauge, 0.0, alpha)
    test_momenta = ((0, 0, 0, 1), (2, 0, 1, 0), (1, 2, 0, 2), (0, 0, 0, 2))
    for p in (p_plus, p_minus):
        for idx in test_momenta:
            q = frequencies[list(idx)]
            np.testing.assert_allclose(wave(p + q, sites).conj().T @ d1 @ wave(p, sites),
                                       fft_vertex(p, q, midpoint[idx], gammas, len(sites)),
                                       atol=3e-14)
    rhs = d1 @ low
    free_low = low.conj().T @ d0 @ low
    high_solution = la.solve(d0, rhs) - low @ la.solve(free_low, low.conj().T @ rhs)
    coefficient = hermitian(low.conj().T @ (d2 @ low - d1 @ high_solution))
    expected = coefficient - alpha * np.eye(coefficient.shape[0])
    errors = []
    for h in (0.012, 0.006, 0.003):
        dp = build_operators(n, sites, gammas, gauge, h, alpha)[0]
        dm = build_operators(n, sites, gammas, gauge, -h, alpha)[0]
        schur_plus = la.inv(low.conj().T @ la.solve(dp, low))
        schur_minus = la.inv(low.conj().T @ la.solve(dm, low))
        centered = hermitian((schur_plus + schur_minus - 2 * free_low) / (2 * h * h))
        error = np.linalg.norm(centered - expected, ord=2)
        errors.append(error)
        print(f"Thermal N={n}, h={h:g}, second-order Schur error = {error:.8g}")
    assert errors[2] < errors[1] / 3.8 < errors[0] / 3.8**2
    assert np.linalg.norm(coefficient[:12, 12:]) > 1e-4
    assert np.linalg.norm(coefficient[:12, :12] - np.trace(coefficient[:12, :12]) / 12
                          * np.eye(12)) > 1e-4


if __name__ == "__main__":
    exact_integral_brackets()
    midpoint_approximation()
    transverse_gaussian(4)  # Include even-N midpoint Nyquist reality and transversality.
    replay_thermal_schur()
