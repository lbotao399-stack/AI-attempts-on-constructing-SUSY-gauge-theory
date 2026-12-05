"""Replay the 2D magnetic index, thermal inverse and physical-row comparison."""

from pathlib import Path
from runpy import run_path

import numpy as np
import sympy as sp


def magnetic_index(charge, twist):
    # A Fourier transform in y splits the n by n torus into gcd(|q|,n)
    # sectors. The phase on its wrapping x link shifts the y momentum by q.
    n = 32
    phi = 2*np.pi/n**2
    alternating = 1/4000
    assert 2*np.sin((phi + 2*alternating)/2) < 1/120
    assert 2*np.sin(phi + 2*alternating) < 1/60
    total = 0
    for orbit in (0, 1):
        momenta = list(range(orbit, n, 2))
        rows = [(x, j) for j in momenta for x in range(n)]
        index = {site: k for k, site in enumerate(rows)}
        size = len(rows)
        shift = np.zeros((size, size), complex)
        phases = []
        for k, (x, j) in enumerate(rows):
            if x+1 < n:
                shift[k, index[x+1, j]] = 1
            else:
                shift[k, index[0, (j+charge) % n]] = np.exp(1j*twist[0])
            phases.append((2*np.pi*j + twist[1])/n + charge*(phi*x + (-1)**x*alternating))
        scalar = np.diag(1 - np.cos(phases)) - (shift + shift.conj().T)/2
        dx = (shift - shift.conj().T)/2
        sy = np.diag(np.sin(phases))
        # Gamma_x and Gamma_y are Pauli matrices, grading is sigma_3.
        wilson = np.block([[scalar, dx+sy], [-dx+sy, -scalar]])
        assert np.max(np.abs(wilson-wilson.conj().T)) < 1e-14
        spectrum = np.linalg.eigvalsh(wilson)
        assert np.min(abs(spectrum)) > 1/np.sqrt(2)
        total += (np.count_nonzero(spectrum < 0) - np.count_nonzero(spectrum > 0))//2
    return total


def thermal_slices(fixture):
    data = fixture["spin_matrices"]()
    gamma = [np.array(g, complex) for g in data[0]]
    chir = np.kron(np.array(data[1], complex), np.eye(3))
    identity = np.eye(12)
    gamma4 = np.kron(gamma[3], np.eye(3))
    spatial = -identity.astype(complex)
    # Single-site spatial torus with three noncommuting SU(2) links; N_t is varied.
    for j in range(3):
        transport = fixture["adjoint"](fixture["cayley_link"](j, (j+1)/230))
        spatial += identity - np.kron(np.eye(4), (transport+transport.T)/2)
        spatial += np.kron(gamma[j], (transport-transport.T)/2)
    def matrix(phase, temporal):
        shift = np.exp(1j*phase)*temporal
        ungraded = spatial + identity - np.kron(np.eye(4), (shift+shift.conj().T)/2)
        ungraded += gamma4 @ np.kron(np.eye(4), (shift-shift.conj().T)/2)
        values, basis = np.linalg.eigh(chir @ ungraded)
        assert min(abs(values)) > 1/np.sqrt(2)
        polarity = (basis*np.sign(values)) @ basis.conj().T
        return (identity + chir @ polarity)/2

    for length in (12, 48, 96):
        angles = (2*np.arange(length)+1)*np.pi/length
        for total_angle in (0.0, 1.5):
            temporal = fixture["adjoint"](fixture["cayley_link"](0, np.tan(total_angle/(4*length))))
            inverse = []
            for phase in angles:
                block = matrix(phase, temporal)
                gap = np.linalg.svd(block, compute_uv=False)[-1]
                assert gap >= np.sin((np.pi-total_angle)/length)/14 - 1e-12
                inverse.append(np.linalg.inv(block))
            # Restoring the AP phase changes no block norm.
            coefficients = np.fft.ifft(inverse, axis=0)
            assert max(np.linalg.svd(coefficients, compute_uv=False)[:, 0]) < 4
            for energy in (-1.5, -0.02, 0, 0.1, 1.4):
                transfer = 1/(1-np.exp(-energy-1j*angles))
                transformed = np.exp(1j*np.pi*np.arange(length)/length)*np.fft.ifft(transfer)
                exact = np.exp(-energy*np.arange(length))/(1+np.exp(-length*energy))
                assert np.linalg.norm(transformed-exact, np.inf) < 3e-13


def signed_frequency_quadrature():
    v, z = sp.symbols("v z")
    for size in range(1, 9):
        # z runs through the roots of -1. Their factors are 1-vz.
        assert sp.resultant(z**size+1, 1-v*z, z).expand() == 1+v**size
    for zero_quartets, frequencies in ((0, ()), (0, (1, 3)), (1, (1, 2)), (2, ())):
        def profile(radius):
            return radius**(2*zero_quartets)*sp.prod(max(1, (radius*f)**2) for f in frequencies)
        for radius in (sp.Rational(1, 3), sp.Rational(1, 2), sp.Rational(3, 4)):
            small = radius/2
            count = zero_quartets + sum(1 for f in frequencies if small*f > 1)
            if count:
                assert profile(small) <= profile(radius)/4
            else:
                assert profile(small) == (1 if zero_quartets == 0 else 0)
    print("Eight exact phase products and ordered threshold fixtures passed")


def original_pfaffian_quadrature(fixture, kind):
    links = fixture["links"]("curved_rational" if kind == "curved" else "flat_holonomy_with_zero_modes")
    if kind == "detuned":
        links[(0, 0, 0, 0), 0] = fixture["cayley_link"](2, 1/1024)
    fine = fixture["matrices"](links)
    charge, d = fine["C"], fine["overlap"]
    left, singular, right_h = np.linalg.svd(d)
    good = singular > 1e-11
    kernel = right_h[~good].conj().T
    pseudo = (right_h[good].conj().T / singular[good]) @ left[:, good].conj().T
    # Complete spin/color rows on one fine site. In the last fixture the four
    # neutral spin rows on that site cannot saturate the eight charged zeros.
    rows = [2, 5, 8, 11] if kind == "undetected" else list(range(12))
    q = np.eye(len(d))[rows]
    pf = fixture["pfaffian"]
    charge_pf = pf(charge)
    rank = len(rows)
    x = 0.4
    projector = q.T @ q
    def polynomial(z):
        return (1-z)**(rank//2) * pf(charge @ (d + z/(1-z)*projector))/charge_pf

    if kind == "undetected":
        assert kernel.shape[1] == 8 and np.linalg.norm(q @ kernel) < 1e-11
        assert max(abs(polynomial(z)) for z in (x, 1j*x, -x)) < 1e-45
        print("Undetected eight-mode thermal kernel: three original Pfaffians vanish to the declared tolerance")
        return
    kernel_dim = kernel.shape[1]
    assert kernel_dim == (8 if kind == "resonant" else 0)
    frame, detected, _ = np.linalg.svd(q @ kernel, full_matrices=True)
    assert np.all(detected > 1e-10)
    complement = frame[:, kernel_dim:]
    compressed = complement.conj().T @ q @ (pseudo - np.eye(len(d)) + kernel @ kernel.conj().T) @ q.T @ complement
    skew = (compressed - compressed.conj().T)/2
    frequencies = np.linalg.eigvalsh(-1j*skew)
    positive = frequencies[frequencies > 1e-9]
    prefactor = np.exp(np.log(singular[good]).sum()/2) * np.prod(detected) * x**(kernel_dim//2)
    floor = prefactor * np.prod(np.maximum(1, (x*positive)**2))**0.5
    expected = prefactor * np.prod(1 + (x*positive)**2)**0.5
    assert abs(polynomial(x)/expected - 1) < 2e-7
    if kind == "detuned":
        assert max(x*positive) > 1
    for size in (1, 3, 8):
        phases = (np.pi + (2*np.arange(size)+1)*np.pi/size)/2
        mean = np.exp(np.log([abs(polynomial(x*np.exp(1j*t))) for t in phases]).mean())
        assert 1-2e-7 <= mean/floor <= 2**(rank/(4*size)) + 2e-7
    print(f"{kind}: positive source and three phase quadratures of the original 192-coordinate Pfaffian passed")


if __name__ == "__main__":
    fixture = run_path(str(Path(__file__).with_name("verify_overlap.py")))
    for twist in ((0, 0), (2*np.pi/3, -2*np.pi/3)):
        result = [magnetic_index(charge, twist) for charge in (-2, 2)]
        assert abs(result[0]) == 2 and result[0] == -result[1], result
        print("32-by-32 admitted flux plane; two adjoint charge indices:", result)
    thermal_slices(fixture)
    print("Six static thermal inverses and 30 complete antiperiodic Fourier sums passed")
    signed_frequency_quadrature()
    for kind in ("curved", "detuned", "resonant", "undetected"):
        original_pfaffian_quadrature(fixture, kind)
