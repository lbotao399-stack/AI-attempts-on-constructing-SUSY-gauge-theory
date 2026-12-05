"""Compare a direct thermal block calculation with both-endpoint Fourier aliases."""

from itertools import permutations, product
from math import prod

import numpy as np


def clifford_matrices():
    first = np.array([[0, 1], [1, 0]])
    second = np.array([[0, -1j], [1j, 0]])
    third = np.diag([1, -1])
    return [np.kron(first, pauli) for pauli in (first, second, third)] + [
        np.kron(second, np.eye(2))
    ]


def thermal_momenta(side):
    frequencies = 2 * np.pi * np.fft.fftfreq(side)
    axes = [frequencies] * 3 + [frequencies + np.pi / side]
    return np.stack(np.meshgrid(*axes, indexing="ij"), axis=-1)


def centered_symbol(momenta, gamma):
    sines = np.sin(momenta)
    scalar = -1 + (1 - np.cos(momenta)).sum(axis=-1)
    wilson = scalar[..., None, None] * np.eye(4) + 1j * np.einsum(
        "...i,ijk->...jk", sines, gamma
    )
    radius = np.sqrt(scalar**2 + (sines**2).sum(axis=-1))
    overlap = (np.eye(4) + wilson / radius[..., None, None]) / 2
    return np.linalg.inv(overlap) - np.eye(4)


def thermal_transform(values, side, inverse=False):
    phase = np.exp(1j * np.pi * np.arange(side) / side).reshape(1, 1, 1, side, 1)
    axes = (0, 1, 2, 3)
    if inverse:
        return phase * np.fft.ifftn(values, axes=axes, norm="ortho")
    return np.fft.fftn(phase.conj() * values, axes=axes, norm="ortho")


def check_blocked_inverse(width, coarse_side):
    fine_side = width * coarse_side
    gamma = clifford_matrices()
    rng = np.random.default_rng(305)
    coordinates = rng.standard_normal((coarse_side,) * 4 + (4,)) + 1j * rng.standard_normal(
        (coarse_side,) * 4 + (4,)
    )
    lifted = coordinates / width**2
    for axis in range(4):
        lifted = np.repeat(lifted, width, axis=axis)
    momenta = thermal_momenta(fine_side)
    source = thermal_transform(lifted, fine_side)
    fine_result = np.einsum("...ij,...j->...i", centered_symbol(momenta, gamma), source)
    fine_result = thermal_transform(fine_result, fine_side, inverse=True)
    cell_shape = (coarse_side, width) * 4 + (4,)
    direct = fine_result.reshape(cell_shape).sum(axis=(1, 3, 5, 7)) / width**3

    # Assemble the alias multiplier independently from the sine and Wilson scalar.
    symbols = np.zeros((coarse_side,) * 4 + (4, 4), dtype=complex)
    total_weights = np.zeros((coarse_side,) * 4)
    for index in np.ndindex((fine_side,) * 4):
        k = momenta[index]
        sines = np.sin(k)
        scalar = -1 + np.sum(1 - np.cos(k))
        radius = np.sqrt(scalar**2 + sines @ sines)
        means = np.exp(1j * k[:, None] * np.arange(width)).mean(axis=1)
        weight = prod(np.abs(means)**2)
        coarse = tuple(i % coarse_side for i in index)
        symbols[coarse] += -1j * weight * np.einsum("i,ijk->jk", sines, gamma) / (
            width * (radius + scalar)
        )
        total_weights[coarse] += weight
    prediction = np.einsum("...ij,...j->...i", symbols, thermal_transform(coordinates, coarse_side))
    prediction = thermal_transform(prediction, coarse_side, inverse=True)
    error = np.max(np.abs(prediction - direct))
    assert error < 1e-12 and np.max(np.abs(total_weights - 1)) < 1e-13
    print(f"Direct thermal lift/inverse/average, width {width}, side {coarse_side}: {error:.2e}")

    # Three adjoint colors and the four spin slots give one quarter of a log per slot.
    strength = 2 * width / (width + 1)
    tilted = np.eye(4) + strength * symbols
    determinant = np.zeros(tilted.shape[:-2], dtype=complex)
    for perm in permutations(range(4)):
        inversions = sum(perm[i] > perm[j] for i in range(4) for j in range(i + 1, 4))
        determinant += (-1)**inversions * prod(tilted[..., i, perm[i]] for i in range(4))
    assert determinant.real.min() > 0 and abs(determinant.imag).max() < 1e-12
    free_pressure = (3 / 2) * np.log(determinant.real).sum() / (12 * coarse_side**4)
    frequencies = np.linalg.svd(symbols, compute_uv=False)
    spectral_pressure = np.log1p((strength * frequencies)**2).mean() / 4
    assert abs(free_pressure - spectral_pressure) < 1e-13
    print(f"Centered Majorana pressure per spin-color slot: {free_pressure:.12f}")


def common_grid():
    width, fine_side = 3, 96
    first = [(0, 0, 0, 0), (1, 1, 0, 0), (95, 1, 0, 0)]
    second = [(0, 0, 0, 0), (95, 1, 0, 0), (2, 1, 0, 0)]
    origins = list(product(range(width), repeat=4))

    def same_axis(left, right, origin):
        return (left - origin) % fine_side // width == (right - origin) % fine_side // width

    def count_pairs(sites, origin):
        return sum(
            all(same_axis(left[i], right[i], origin[i]) for i in range(4))
            for left, right in product(sites, repeat=2)
        )

    first_readings = [count_pairs(first, origin) for origin in origins]
    second_readings = [count_pairs(second, origin) for origin in origins]
    direct = sum(a*b for a, b in zip(first_readings, second_readings))
    intersections = 0
    for left, right in product(first, repeat=2):
        for start, end in product(second, repeat=2):
            intersections += prod(
                sum(same_axis(left[i], right[i], offset) and same_axis(start[i], end[i], offset)
                    for offset in range(width))
                for i in range(4)
            )
    assert intersections == direct
    assert direct * len(origins) != sum(first_readings) * sum(second_readings)
    print(f"Common translated-grid intersection, {len(origins)} origins: {direct}")


if __name__ == "__main__":
    check_blocked_inverse(3, 2)
    check_blocked_inverse(3, 4)
    common_grid()
