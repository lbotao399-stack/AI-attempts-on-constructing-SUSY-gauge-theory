"""Thermal overlap link variations and Gaussian fourth moments in issue 305."""
from itertools import product
from pathlib import Path
from runpy import run_path

import numpy as np
import sympy as sp


def check_fine_matrix():
    source = run_path(str(Path(__file__).with_name("verify_overlap.py")))
    field = source["links"]("flat_holonomy_with_zero_modes")
    fine = source["matrices"]
    matrices = fine(field)
    base = matrices["overlap"]
    _, singular, right = np.linalg.svd(base)
    assert np.count_nonzero(singular < 1e-11) == 8
    modes = right.conj().T[:, -8:]
    # The existing complete microscopic replay is the 2^4 thermal lattice.
    length = 2
    log_reference = (np.log(singular[:-8]).sum() - 8 * np.log(length)) / 2
    link = ((0, 0, 0, 0), 0)
    step = 2.0**-12
    for axis in ((0, 0, 1), (3/5, 0, 4/5), (1, 0, 0)):
        generator = sum(x * mat for x, mat in zip(axis, source["PAULI"], strict=True))
        varied = []
        for sign in (-1, 1):
            shifted = field.copy()
            shifted[link] = (np.cos(step) * np.eye(2) + sign * 1j * np.sin(step) * generator) @ field[link]
            varied.append(fine(shifted)["overlap"])
        compressed = modes.conj().T @ ((varied[1] - varied[0]) / (2 * step)) @ modes
        slopes = np.linalg.svd(compressed, compute_uv=False)
        assert np.max(abs(length**4 * slopes - abs(axis[2]))) < 2e-7
        changed = np.linalg.svd(varied[1], compute_uv=False)
        if axis[2] == 0:
            assert np.count_nonzero(changed < 1e-11) >= 4
        else:
            log_ratio = np.log(changed).sum() / 2 - log_reference
            scaled = np.exp(12 * np.log(length) - 4 * np.log(step) + log_ratio)
            assert abs(scaled - axis[2]**4) < 3e-5
    # Fix the detuning at the crossover and change the spatial color axis.
    alpha = step / length**3
    phase = alpha / (2*length)
    detuned = field.copy()
    temporal = np.cos(phase) * np.eye(2) + 1j * np.sin(phase) * source["PAULI"][2]
    for site in source["SITES"]:
        detuned[site, 3] = temporal @ field[site, 3]
    axis = (3/5, 0, 4/5)
    generator = sum(x * mat for x, mat in zip(axis, source["PAULI"], strict=True))
    detuned[link] = (np.cos(step) * np.eye(2) + 1j * np.sin(step) * generator) @ field[link]
    changed = np.linalg.svd(fine(detuned)["overlap"], compute_uv=False)
    scaled = np.exp(12*np.log(length) - 4*np.log(step) + np.log(changed).sum()/2 - log_reference)
    assert abs(scaled - (axis[2]**2 + 1/4)**2) < 3e-5
    print("192-coordinate thermal overlap: eight slopes on three axes, two full Pfaffian ratios, equatorial kernel and detuned ratio passed")


def check_gaussian_weights():
    y = sp.symbols("y", real=True)
    density = sp.sqrt(3 / sp.pi) * sp.exp(-3*y**2)
    second, fourth = [sp.integrate(y**d * density, (y, -sp.oo, sp.oo)) for d in (2, 4)]
    assert (second, fourth) == (sp.Rational(1, 6), sp.Rational(1, 12))
    for counts in product(range(4), repeat=4):
        directional = sum(k * fourth + 3*k*(k-1)*second**2 for k in counts)
        cross = sum(2*counts[i]*counts[j]*second**2 for i in range(4) for j in range(i))
        assert 36 * (directional + cross) == sum(counts)**2 + 2*sum(k*k for k in counts)
    width = sp.symbols("w", positive=True)
    angle = sp.symbols("alpha", real=True)
    # After multiplying the variance by the appropriate N and beta powers,
    # the Gaussian and one-dimensional uniform moments give the three coefficients.
    averaged = sp.integrate(fourth + second*angle**2/2 + angle**4/16,
                            (angle, -width, width))/(2*width)
    assert sp.expand(averaged) == fourth + width**2/36 + width**4/80
    print("one-link coefficient 12, 256 direction-count patterns and three holonomy coefficients passed exactly")


if __name__ == "__main__":
    check_fine_matrix()
    check_gaussian_weights()
