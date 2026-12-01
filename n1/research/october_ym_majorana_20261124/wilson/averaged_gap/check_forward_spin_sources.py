"""Exact finite-field Wilson and clover checks, plus rational path weights."""

from fractions import Fraction
from itertools import product
from math import comb
from pathlib import Path
import sys

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "ward_ensemble"))
from ward_sample import GAMMA, BIVECTOR
from wilson_gauge import adjoint, curvature


def inverse(matrix, prime):
    size = len(matrix)
    augmented = np.column_stack((matrix, np.eye(size, dtype=np.int64))) % prime
    for col in range(size):
        pivot = col + int(np.flatnonzero(augmented[col:, col])[0])
        augmented[[col, pivot]] = augmented[[pivot, col]]
        pivot_inverse = pow(int(augmented[col, col]), -1, prime)
        row = (augmented[col] * pivot_inverse) % prime
        augmented = (augmented - augmented[:, col, None] * row) % prime
        augmented[col] = row
    return augmented[:, size:]


def fixture():
    shape = (9, 2, 1, 1)
    sites = np.arange(np.prod(shape)).reshape(shape)
    coords = np.indices(shape).reshape(4, -1).T
    forward = np.column_stack([np.roll(sites, -1, axis=i).ravel() for i in range(4)])
    backward = np.column_stack([np.roll(sites, 1, axis=i).ravel() for i in range(4)])
    # Binary tetrahedral quaternions. The existing clover and adjoint routines
    # use only binary-exact arithmetic on this fixture.
    quaternions = np.array(list(product((-0.5, 0.5), repeat=4)) + list(np.eye(4)))
    rng = np.random.default_rng(149)
    links = quaternions[rng.integers(len(quaternions), size=(len(coords), 4))]
    rotations = adjoint(links)
    assert np.array_equal(rotations, rotations.astype(np.int64))
    fields, _ = curvature(links, (coords, forward, backward))
    assert np.array_equal(4 * fields, (4 * fields).astype(np.int64))
    shifts = []
    for axis in range(4):
        shift = np.zeros((3 * len(coords), 3 * len(coords)), dtype=np.int64)
        for site, neighbor in enumerate(forward[:, axis]):
            sign = -1 if axis == 0 and coords[site, 0] == shape[0] - 1 else 1
            shift[3*site:3*site+3, 3*neighbor:3*neighbor+3] = sign * rotations[site, axis]
        assert np.array_equal(shift @ shift.T, np.eye(len(shift)))
        shifts.append(shift)
    assert not np.array_equal(shifts[0] @ shifts[1], shifts[1] @ shifts[0])
    return coords, shifts, (4 * fields).astype(np.int64)


def check_field(prime):
    coords, shifts, four_fields = fixture()
    unit_i = next(x for x in range(1, prime) if x*x % prime == prime-1)

    def encode(matrix):
        return (matrix.real.astype(np.int64) + unit_i*matrix.imag.astype(np.int64)) % prime

    spin_identity = np.eye(4, dtype=np.int64)
    unit = np.eye(4 * len(shifts[0]), dtype=np.int64)
    half = pow(2, -1, prime)
    fourth = pow(4, -1, prime)
    mass = pow(2592, -1, prime)
    dirac = (4 + mass) * unit
    for gamma, shift in zip(GAMMA, shifts):
        forward_projector = (half * (spin_identity - encode(gamma))) % prime
        backward_projector = (spin_identity - forward_projector) % prime
        dirac -= np.kron(forward_projector, shift) + np.kron(backward_projector, shift.T)
    dirac %= prime
    size = len(dirac) // 2
    eye = unit[:size, :size]
    top, cross = dirac[:size, :size], dirac[:size, size:]
    lower_cross, backward = dirac[size:, :size], dirac[size:, size:]
    spatial_hops = sum(shift + shift.T for shift in shifts[1:]) * half % prime
    assert np.array_equal(backward, ((4 + mass)*eye - np.kron(np.eye(2, dtype=np.int64), spatial_hops + shifts[0])) % prime)
    backward_inverse = inverse(backward, prime)
    full = inverse(dirac, prime)
    retained = inverse((top - ((cross @ backward_inverse) % prime) @ lower_cross) % prime, prime)
    assert np.array_equal(full[:size, :size], retained)
    left = np.vstack((eye, (-backward_inverse @ lower_cross) % prime))
    right = np.column_stack((eye, (-cross @ backward_inverse) % prime))
    reduced = (((left @ retained) % prime) @ right) % prime
    reduced[size:, size:] = (reduced[size:, size:] + backward_inverse) % prime
    assert np.array_equal(reduced, full)
    hopping = ((4 + mass)*eye - backward) * pow(4 + mass, -1, prime) % prime
    power, truncated = eye.copy(), np.zeros_like(eye)
    for _ in range(5):
        truncated = (truncated + pow(4 + mass, -1, prime)*power) % prime
        power = (power @ hopping) % prime
        assert np.array_equal((backward_inverse - truncated) % prime, (power @ backward_inverse) % prime)

    # Keep the actual worker's unaveraged sink row and single spatial-volume
    # divisor. Check its coherent sign against the conjugated source column.
    nspace = np.count_nonzero(coords[:, 0] == 0)
    divisor = pow(int(nspace), -1, prime)
    sqrt_volume = next(x for x in range(1, prime) if x*x % prime == nspace)
    sheet_factor = pow(sqrt_volume, -1, prime)
    blades = np.array([encode(blade) for blade in BIVECTOR])
    conjugates = np.array([encode(blade.conjugate()) for blade in BIVECTOR])
    gamma_fields, conjugate_fields = [], []
    for planes in (slice(0, 3), slice(3, 6)):
        def clover(matrices):
            return fourth * (np.einsum("xpc,pij->ixcj", four_fields[:, planes], matrices[planes]) % prime) % prime
        gamma_fields.append(clover(blades))
        conjugate_fields.append(clover(conjugates))

    nonzero = set()
    cases = 0
    for origin in (0, 8):
        input_mask = coords[:, 0] == origin
        for gap in (2, 3, 4):
            output_mask = coords[:, 0] == (origin + gap) % 9
            seam = -1 if origin + gap >= 9 else 1
            for spin in range(4):
                sigma = 1 if spin < 2 else -1
                for sink, source in product(range(2), repeat=2):
                    source_column = (gamma_fields[source][:, :, :, spin] * input_mask[None, :, None]).ravel()
                    sink_row = -sigma * (gamma_fields[sink][spin].transpose(2, 0, 1) * output_mask[None, :, None]).ravel()
                    adjoint_column = (conjugate_fields[sink][:, :, :, spin] * output_mask[None, :, None]).ravel()
                    assert np.array_equal(sink_row % prime, sigma * adjoint_column % prime)
                    sym_sink = (seam * sigma * sheet_factor * adjoint_column) % prime
                    sym_source = (sheet_factor * source_column) % prime
                    converted_sink = (sym_sink @ left) % prime
                    converted_source = (right @ sym_source) % prime
                    contact = ((sym_sink[size:] @ backward_inverse) % prime) @ sym_source[size:]
                    worker = (((seam * sink_row @ full) % prime) @ ((divisor * source_column) % prime)) % prime
                    converted = ((((converted_sink @ retained) % prime) @ converted_source) + contact) % prime
                    assert worker == converted
                    if worker:
                        nonzero.add((sigma, sink, source))
                    cases += 1
    assert len(nonzero) == 8
    return cases


def check_paths():
    mass = Fraction(1, 2592)
    q = 1/(1+mass)
    rho = (3+q)/(4+mass)
    assert 0 < q < 1 and 0 < rho < 1
    for length in range(41):
        count = sum(comb(length, j) * 3**(length-j) * q**j for j in range(length+1))
        assert count/(4+mass)**(length+1) == rho**length/(4+mass)
    pairs = 0
    for period in range(12, 121, 3):
        for gap in (period//3-1, period//3, period//3+1):
            for hops in range(3*period):
                residue = (gap+hops) % period
                distance = min(residue, period-residue)
                assert hops + distance >= min(gap+2*hops, period-gap)
                pairs += 1
    return pairs


if __name__ == "__main__":
    cases = sum(check_field(p) for p in (65521, 65537))
    print(f"{cases} original spin, plane, origin and lag contractions in two prime fields")
    print(f"41 rational path weights and {check_paths()} torus distance bounds")
