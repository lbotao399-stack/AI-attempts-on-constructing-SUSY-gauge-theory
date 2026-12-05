"""Finite checks of the physical-row estimates on a thermal Fourier subspace."""

from fractions import Fraction
from itertools import product
from math import prod
from pathlib import Path
from runpy import run_path

import numpy as np


def carried_paths(position, side):
    """Root to site in descending ternary digits, increasing axes per digit."""
    directions = []
    stride = side // 3
    while stride:
        for axis, coordinate in enumerate(position):
            directions.extend([axis] * (stride * ((coordinate // stride) % 3)))
        stride //= 3
    return directions


def check_carry_examples():
    for side in (3, 9, 27, 81):
        child = side // 3
        # Other two coordinates affect neither the 12-flux area nor the
        # selected first-coordinate root links before the first child step.
        for second in range(child, 2 * child):
            for third, fourth in ((0, 0), (side-1, child)):
                readings = []
                for first in (child - 1, child):
                    coordinate = [0] * 4
                    area = crossings = 0
                    steps = carried_paths((first, second, third, fourth), side)
                    if first == child - 1:
                        steps.append(0)
                    for axis in steps:
                        if axis == 1:
                            area += coordinate[0]
                        if axis == 0 and coordinate[0] < child and coordinate[1:] == [0, 0, 0]:
                            crossings += 1
                        coordinate[axis] += 1
                    assert coordinate == [child, second, third, fourth]
                    readings.append((area, crossings))
                assert child**2 <= readings[1][0] - readings[0][0] <= 2 * child**2
                assert readings[1][1] - readings[0][1] == child
    print("Four ternary scales: line holonomy and projected flux area passed")


def quartet_identity():
    # Actual cross term is negative for these two quaternionic row projections.
    first_weight, second_weight = Fraction(9, 25), Fraction(25, 169)
    first_amplitude = Fraction(3*4, 25) * Fraction(4, 3)
    second_amplitude = -Fraction(4*3, 25) * Fraction(12, 5)
    vacuum = first_weight * second_weight
    diagonal = vacuum * (first_amplitude**2 + second_amplitude**2)
    cross = 2 * vacuum * first_amplitude * second_amplitude
    assert diagonal == Fraction(244224, 2640625)
    assert cross == -Fraction(41472, 528125)
    assert vacuum * (first_amplitude + second_amplitude)**2 == Fraction(36864, 2640625)
    print("Exact rational quartet self terms and their signed interference passed")


def sector_mass_fixture():
    # Each entry is (charge, quartet spectrum, Haar-test weight, projection
    # volume). A zero quartet in excess of |charge| is an accidental kernel.
    third = Fraction(1, 3)
    fields = ((0, (third, third, 1), 2, 0), (0, (0, third, 1), 1, 0),
              (1, (0, third, 1), 3, Fraction(1, 4)),
              (1, (0, 0, third), 2, 0), (-1, (0, third, third), 1, third),
              (2, (0, 0, third), 3, 0))
    vacuum = sum(weight * prod(spectrum) for _, spectrum, weight, _ in fields)
    for mass in (Fraction(1, 8), Fraction(1, 32), Fraction(1, 256)):
        total = 0
        for charge_sector in (-1, 0, 1, 2):
            sector = leading = projected = projected_leading = 0
            for charge, spectrum, weight, volume in fields:
                if charge != charge_sector:
                    continue
                remaining = spectrum[abs(charge):]
                assert all(value == 0 for value in spectrum[:abs(charge)])
                reduced = prod(value + (1-value)*mass**2 for value in remaining)
                full = prod(value + (1-value)*mass**2 for value in spectrum)
                assert full == mass**(2*abs(charge)) * reduced
                sector += weight * full
                leading += weight * prod(remaining)
                projected += weight * reduced * volume
                projected_leading += weight * prod(remaining) * volume
            assert leading > 0
            assert 0 <= sector/mass**(2*abs(charge_sector)) - leading <= 36*mass**2
            assert 0 <= (projected - projected_leading)/vacuum <= 36*mass**2/vacuum
            total += sector
        assert 0 <= total/vacuum - 1 <= 36*mass**2/vacuum
    print("Four exact charge-sector comparisons at three masses, including accidental zeros, passed")


def massive_quadratic_fixture(fixture):
    # Rank twelve gives a centered polynomial of degree at most six, so
    # eight Fourier phases recover its quadratic coefficient exactly in
    # exact arithmetic. Include a field with an eight-dimensional kernel.
    for kind in ("curved_rational", "flat_holonomy_with_zero_modes"):
        matrices = fixture["matrices"](fixture["links"](kind))
        d, charge = matrices["overlap"], matrices["C"]
        fine = np.eye(len(d))
        rows = fine[:12]
        measured = []
        coefficients_by_mass = []
        for mass in (-0.2, 0.2):
            dm = mass*fine + (1-mass)*d
            a = rows @ (fine-d) @ np.linalg.solve(dm, rows.T)
            hermitian = (a + a.conj().T)/2
            skew = (a - a.conj().T)/2
            h = np.linalg.eigvalsh(hermitian)
            if mass > 0:
                assert min(h) >= -1e-12
            assert max(abs(h[::2] - h[1::2])) < 1e-11
            value = np.linalg.norm(skew)**2/4 + (h.sum()**2 - 2*(h @ h))/8
            measured.append(value)
            vacuum = fixture["pfaffian"](charge @ dm)
            samples = []
            for j in range(8):
                phase = np.exp(2j*np.pi*j/8)
                strength = phase/3
                shifted = dm + strength/(1-strength)*(rows.T @ rows)
                centered = (1-strength)**6 * fixture["pfaffian"](charge @ shifted)/vacuum
                samples.append(centered)
            coefficients = np.fft.fft(samples)[:7]/8 * (3/(1-mass))**np.arange(7)
            assert max(abs(coefficients.imag)) < 1e-9
            coefficients = coefficients.real
            coefficients_by_mass.append(coefficients)
            assert abs(coefficients[2] - value) < 1e-9
            if mass > 0:
                assert min(coefficients) > -1e-9
                for radius in (0.125, 0.9):
                    responses = []
                    for sign in (-1, 1):
                        x = sign*radius/(1-mass)
                        shifted = dm + x/(1-x)*(rows.T @ rows)
                        responses.append((1-x)**6 * fixture["pfaffian"](charge @ shifted)/vacuum)
                    average = sum(responses)/2
                    even = sum(coefficients[j]*radius**j for j in (0, 2, 4, 6))
                    assert even >= 1-1e-9 and abs(average-even) < 1e-8
        assert abs(measured[0] - measured[1]) < 1e-10
        assert max(abs(coefficients_by_mass[0] - (-1)**np.arange(7)*coefficients_by_mass[1])) < 1e-8
    print("Four quadratic-observable checks and 28 mass-parity slots from 32 Pfaffian phases passed")
    print("Four all-degree even projections recomputed from eight real signed Pfaffians passed")


def thermal_plane(fixture):
    # On the thermal 6^4 lattice take zero momentum in axes 2 and 3.
    # Links on these axes are identity; links on axes 1 and 4 depend on
    # the two active coordinates only. Both D and the physical 3^4 row
    # map preserve this sector, with the exact 1/3 plane row coefficient.
    side, width = 6, 3
    sites = list(product(range(side), repeat=2))
    size = len(sites) * 12
    identity = np.eye(size)
    gamma, grading, spin_j = fixture["spin_matrices"]()
    chir = np.kron(np.eye(len(sites)), np.kron(np.array(grading, complex), np.eye(3)))
    charge = np.kron(np.eye(len(sites)), np.kron(np.array(-spin_j * grading, complex), np.eye(3)))
    links = {}
    fundamental = {}
    for x, t in sites:
        for axis in range(2):
            signed = ((-1)**(x + t + axis) * (1 + (x + 2*t + axis) % 3)) / 16000
            u = fixture["cayley_link"]((x + t + axis) % 3, signed)
            fundamental[x, t, axis] = u
            links[x, t, axis] = np.kron(np.eye(4), fixture["adjoint"](u))
    for x, t in sites:
        p = (fundamental[x,t,0] @ fundamental[(x+1) % side,t,1]
             @ fundamental[x,(t+1) % side,0].conj().T @ fundamental[x,t,1].conj().T)
        assert np.linalg.norm(p - np.eye(2), 2) < 1/120
        assert np.linalg.norm(fixture["adjoint"](p) - np.eye(3), 2) < 1/60

    shifts = []
    h0 = -identity.astype(complex)
    for axis, spin_axis in enumerate((0, 3)):
        shift = np.zeros_like(h0)
        for idx, (x, t) in enumerate(sites):
            neighbor = ((x+1) % side, t) if axis == 0 else (x, (t+1) % side)
            nxt = neighbor[0] * side + neighbor[1]
            seam = -1 if axis == 1 and t == side - 1 else 1
            shift[12*idx:12*idx+12, 12*nxt:12*nxt+12] = seam * links[x,t,axis]
        spin = np.kron(np.eye(len(sites)), np.kron(np.array(gamma[spin_axis], complex), np.eye(3)))
        h0 += identity - (shift + shift.conj().T)/2 + spin @ (shift - shift.conj().T)/2
        shifts.append(shift)
    hermitian = chir @ h0
    assert np.linalg.norm(hermitian - hermitian.conj().T) < 1e-12
    eig, frame = np.linalg.eigh(hermitian)
    assert min(abs(eig)) > 1/np.sqrt(2)
    d = (identity + chir @ ((frame * np.sign(eig)) @ frame.conj().T))/2

    rows = np.zeros((4 * 12, size), complex)
    for idx, (x, t) in enumerate(sites):
        root = (x//width*width, t//width*width)
        coarse = (x//width) * 2 + t//width
        transport = np.eye(12, dtype=complex)
        for i in range(root[0], x):
            transport = transport @ links[i, root[1], 0]
        for j in range(root[1], t):
            transport = transport @ links[x, j, 1]
        rows[12*coarse:12*coarse+12, 12*idx:12*idx+12] = transport / width
    assert np.linalg.norm(rows @ rows.conj().T - np.eye(len(rows))) < 1e-12
    return d, charge, rows, shifts


def check_response(fixture):
    d, charge, rows, shifts = thermal_plane(fixture)
    fine = np.eye(len(d))
    r = len(rows)
    lift = rows.conj().T
    energy = np.linalg.norm(d @ lift)**2
    derivative = sum(np.linalg.norm((fine - shift) @ lift)**2 for shift in shifts)
    assert energy <= 4 * derivative / (1 + 1/np.sqrt(2))**2
    inverse = np.linalg.inv(d) - fine
    assert np.linalg.norm(inverse @ lift)**2/r + 1 >= r/energy - 1e-12
    for mass in (0.04, 0.2, 0.7):
        dm = mass*fine + (1-mass)*d
        valence = np.linalg.solve(dm, lift) - lift
        deficit = 1 - (mass/(1-mass))**2 * np.linalg.norm(valence)**2/r
        expected = np.trace(rows @ (d.conj().T @ d) @ np.linalg.solve(dm.conj().T @ dm, lift)).real/r
        assert abs(deficit - expected) < 3e-12
        assert 0 <= deficit <= energy / (r*mass**2) + 1e-12

    u, modes = np.linalg.eigh(d.conj().T @ d)
    compress = rows @ inverse @ lift
    assert np.linalg.norm(compress + compress.conj().T) < 1e-10
    full_freq = np.linalg.svd(compress, compute_uv=False)
    vacuum_pf = fixture["pfaffian"](charge @ d)
    assert np.max(np.ptp(full_freq.reshape(-1, 4), axis=1)) < 1e-10
    for cut in (0.3, 0.58, 0.82):
        selected = modes[:, u <= cut**2]
        truncated = (rows @ inverse @ selected) @ (selected.conj().T @ lift)
        trace_cost = np.linalg.svd(compress-truncated, compute_uv=False).sum()
        assert trace_cost <= energy / cut**3 + 1e-10
        low_freq = np.linalg.svd(truncated, compute_uv=False)
        for strength in (0.125, 0.5, 0.875):
            exact = np.log1p((strength*full_freq[::4])**2).sum()
            reduced = np.log1p((strength*low_freq[::4])**2).sum()
            assert abs(exact-reduced) <= strength*trace_cost/4 + 1e-10
            # Compute the original signed Pfaffian independently of these frequencies.
            shifted = charge @ (d + strength/(1-strength) * (lift @ rows))
            pf_ratio = fixture["pfaffian"](shifted) / vacuum_pf
            centered = (1-strength)**(r//2) * pf_ratio
            assert abs(centered / np.exp(exact) - 1) < 1e-9
    print("432 fine and 48 terminal coordinates: thermal Wilson sign, three valence masses,")
    print("three spectral cuts and nine original signed source-Pfaffian comparisons passed")

    # Artificially round this test band to test exact-kernel saturation.
    # The asymptotic theorem uses a much smaller, volume-dependent threshold.
    keep = u > 0.3**2
    kernel = modes[:, ~keep]
    kernel_dim = kernel.shape[1]
    assert 0 < kernel_dim < r and kernel_dim % 4 == 0
    rounded = d @ (fine - kernel @ kernel.conj().T)
    assert np.linalg.norm(charge @ rounded + (charge @ rounded).T) < 1e-10
    assert np.linalg.norm(rounded + rounded.conj().T - 2*rounded.conj().T @ rounded) < 1e-10
    image, detected, _ = np.linalg.svd(rows @ kernel, full_matrices=True)
    assert detected.min() > 0.1
    hard = image[:, kernel_dim:]
    skew = hard.conj().T @ compress @ hard
    norm = np.prod(u[keep]**0.25) * np.prod(detected)
    for strength in (0.25, 0.5, 0.75):
        expected = (norm * strength**(kernel_dim//2)
                    * np.exp(np.linalg.slogdet(np.eye(len(skew)) + strength*skew)[1]/2))
        shift = rounded + (strength/(1-strength)) * lift @ rows
        signed = ((1-strength)**(r//2) * fixture["pfaffian"](charge @ shift)
                  / fixture["pfaffian"](charge))
        assert abs(signed/expected - 1) < 1e-8
    print(f"Three original source Pfaffians after rounding {kernel_dim} fully detected modes passed")


if __name__ == "__main__":
    check_carry_examples()
    quartet_identity()
    sector_mass_fixture()
    fixture = run_path(str(Path(__file__).with_name("verify_overlap.py")))
    massive_quadratic_fixture(fixture)
    check_response(fixture)
