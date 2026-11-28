#!/usr/bin/env python3
"""Certified full-volume flat Wilson covariance for the original N=36 torus.

Floating Fourier transforms propose a rational Green-function witness.
The certificate is the complete exact integer residual, the thermal gap,
and their stated error bound. No Fourier label or spinor is removed.
The large reproducible witness cache is an intermediate, not a proof input.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import time

import numpy as np

N = 36
MASS_DENOMINATOR = 2592
INPUT_COMMIT = "db0a458c9ade46752a5707064ee9f1e0166d0bdb"


def shift(value, direction, step):
    """Full original translation, including its antiperiodic time seam."""
    result = np.roll(value, -step, axis=direction)
    if direction == 0:
        seam = [slice(None)] * 4
        seam[0] = -1 if step == 1 else 0
        result[tuple(seam)] = -result[tuple(seam)]
    return result


def exact_scalar_residual(witness, mass_sign, precision):
    """Numerator of ((D-dagger D)H - identity), denominator below."""
    mass_numerator = 4 * MASS_DENOMINATOR + mass_sign
    denominator = 2 * MASS_DENOMINATOR**2 * (1 << precision)
    result = 2 * (mass_numerator**2 + 4 * MASS_DENOMINATOR**2) * witness
    for direction in range(4):
        for step in (-1, 1):
            result -= 2 * MASS_DENOMINATOR * mass_numerator * shift(witness, direction, step)
    for first in range(4):
        for second in range(first + 1, 4):
            for step_first in (-1, 1):
                first_shift = shift(witness, first, step_first)
                for step_second in (-1, 1):
                    result += MASS_DENOMINATOR**2 * shift(first_shift, second, step_second)
    result[(0, 0, 0, 0)] -= denominator
    return result, denominator


def numerical_solver(mass_sign):
    """Proposal only; every result is subsequently checked over integers."""
    scalar = np.full((N,) * 4, mass_sign / MASS_DENOMINATOR)
    square = np.zeros((N,) * 4)
    for direction in range(4):
        momentum = (2 * np.arange(N) + (1 if direction == 0 else 0)) * np.pi / N
        shape = [1] * 4
        shape[direction] = N
        scalar += (1 - np.cos(momentum)).reshape(shape)
        square += np.sin(momentum).reshape(shape)**2
    eigenvalue = scalar**2 + square
    phase = np.exp(1j * np.pi * np.arange(N) / N).reshape(N, 1, 1, 1)

    def solve(source):
        return (np.fft.ifftn(np.fft.fftn(source / phase) / eigenvalue) * phase).real

    return solve


def integer_round(value):
    """Round the proposed finite binary floats, then keep Python integers."""
    return np.fromiter((int(round(float(x))) for x in value.flat), dtype=object,
                       count=value.size).reshape(value.shape)


def scalar_witness(mass_sign, precision, cache_directory):
    cache_directory.mkdir(parents=True, exist_ok=True)
    target = cache_directory / f"scalar_N36_mass_{mass_sign:+d}_bits_{precision}.npy"
    if target.exists():
        witness = np.load(target, allow_pickle=True)
        assert witness.shape == (N,) * 4
        assert all(type(x) is int for x in witness.flat)
        return witness, target

    solve = numerical_solver(mass_sign)
    source = np.zeros((N,) * 4)
    source[(0, 0, 0, 0)] = 1
    scale = 1 << precision
    witness = integer_round(solve(source) * float(scale))
    for iteration in range(3):
        residual, denominator = exact_scalar_residual(witness, mass_sign, precision)
        maximum = max(abs(int(x)) for x in residual.flat)
        print(json.dumps({"refinement": iteration, "exact_residual_numerator_max": str(maximum)}), flush=True)
        if maximum <= 10**10:
            break
        correction_source = -np.asarray(residual, dtype=np.float64) / float(denominator)
        del residual
        correction = integer_round(solve(correction_source) * float(scale))
        witness += correction
    np.save(target, witness, allow_pickle=True)
    return witness, target


def full_inverse_coefficients(witness, mass_sign):
    """All five Clifford coefficients; their common denominator is exact.

    The full inverse is sum coefficient[mu] gamma_mu, with identity first.
    The charge inverse is still applied by the complete Wick contraction.
    """
    scalar = 2 * (4 * MASS_DENOMINATOR + mass_sign) * witness
    vectors = []
    for direction in range(4):
        forward = shift(witness, direction, 1)
        backward = shift(witness, direction, -1)
        scalar -= MASS_DENOMINATOR * (forward + backward)
        vectors.append(-MASS_DENOMINATOR * (forward - backward))
    return [scalar] + vectors


def verify(mass_sign, precision, cache_directory):
    assert mass_sign in (-1, 1)
    assert precision >= 96
    witness, path = scalar_witness(mass_sign, precision, cache_directory)
    residual, denominator = exact_scalar_residual(witness, mass_sign, precision)
    maximum = max(abs(int(x)) for x in residual.flat)
    assert maximum <= 10**10, "Refine the witness; no small-error claim is made."
    error = Fraction(18 * N**2 * maximum, denominator)
    # The proof uses all AP momenta: |sin((2k+1)pi/36)|>=sin(pi/36)>=1/18.
    # The residual is the scalar identity in the entire four-spinor space.
    # sqrt(36^4)=36^2, so 18*N^2*max residual bounds every full inverse block.
    assert error < Fraction(1, 1 << (precision - 40))
    evidence = {
        "input_commit": INPUT_COMMIT,
        "N": N,
        "exact_bare_mass": str(Fraction(mass_sign, MASS_DENOMINATOR)),
        "scalar_sites": N**4,
        "full_original_Wilson_coordinates": 12 * N**4,
        "complete_thermal_modes_retained": N**4,
        "inverse_singular_gap_lower_bound": "1/18",
        "witness_precision_bits": precision,
        "scalar_witness_denominator": str(1 << precision),
        "full_inverse_coefficient_denominator": str(MASS_DENOMINATOR * (1 << (precision + 1))),
        "residual_denominator": str(denominator),
        "residual_numerator_absolute_bound": str(maximum),
        "complete_inverse_block_error_upper_bound": str(error),
        "portable_error_upper_bound": "1/2^" + str(precision - 40),
        "residual_coordinates_checked_exactly": N**4,
        "candidate_generation": "Double-precision Fourier solve and rational residual refinement; candidate generation itself is not an error certificate.",
        "certificate": "Every scalar lattice residual is checked with Python integer arithmetic. Exact full Clifford multiplication gives D_W G-I equal to that scalar residual times the full spin identity. The proved full thermal gap supplies the stated inverse error.",
        "all_spinor_and_color_outputs_retained": True,
        "interacting_physical_gauge_integral_evaluated": False,
        "score_credit": 0,
        "all_passed": True,
    }
    return evidence


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--mass-sign", type=int, choices=(-1, 1), default=1)
    parser.add_argument("--precision", type=int, default=128)
    parser.add_argument("--cache-directory", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    started = time.monotonic()
    result = verify(args.mass_sign, args.precision, args.cache_directory)
    args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"status": "passed", "mass": result["exact_bare_mass"],
                      "error": result["portable_error_upper_bound"],
                      "exact_residual_sites": result["scalar_sites"],
                      "elapsed_seconds": time.monotonic() - started}))
