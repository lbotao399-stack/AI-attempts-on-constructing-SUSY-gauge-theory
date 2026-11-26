"""Integrate the three signed Pfaffians and physical cofactors on the archived link circle."""

from fractions import Fraction
from pathlib import Path
import json
import sys
import numpy as np
from scipy.integrate import quad
from scipy.special import ive
from check_circle_update import frozen_circle
from one_link_ward import WilsonLinkCircle
from wilson_gauge import geometry


def evaluate(directory):
    fixture, links, axis, site, mu = frozen_circle(directory)
    geo = geometry(6)
    masses = [Fraction(-3, 4) + Fraction(i, 5184) for i in (-1, 0, 1)]
    angles = [r["theta"] for r in fixture if r["kind"] == "phase"]
    assert len(angles) == 18
    samples = []
    for mass in masses:
        circle = WilsonLinkCircle(links, geo, float(mass), site, mu, (0, 21, 111, 126))
        samples.append(
            [circle.measure(np.r_[np.cos(t), np.sin(t) * axis]) for t in angles]
        )
    # Wilson energy is harmonic of order one along a single fundamental group rotation.
    prices = np.array([r["plaquette_price"] for r in samples[1]])
    log_w = -8 * 6 * len(links) * (prices - prices[0])
    e = np.fft.fft(log_w[:16]) / 16
    strength = 2 * abs(e[1])
    phase = -np.angle(e[1])
    assert np.allclose(angles[:16], 2 * np.pi * np.arange(16) / 16, rtol=0, atol=2e-15)
    assert (
        np.max(abs(log_w - e[0].real - strength * np.cos(np.array(angles) - phase)))
        < 2e-9
    )
    fourier = np.arange(-6, 7)
    factors = ive(abs(fourier), strength) * np.exp(1j * fourier * phase)
    phi = np.array(angles)
    anchor = max(r["log_abs_pf"] for mass in samples for r in mass)
    estimates = []
    for rows in samples:
        body = np.array([r["sign"] * np.exp(r["log_abs_pf"] - anchor) for r in rows])
        channels = np.array([r["channels"] for r in rows]).reshape(18, 18)
        data = body[:, None] * np.column_stack([np.ones(18), channels])
        coeff = np.fft.fft(data[:16], axis=0)[fourier % 16] / 16
        check = np.einsum(
            "ij,jk->ik", np.exp(1j * phi[:, None] * fourier[None, :]), coeff
        )
        error = float(np.max(abs(check - data)))
        assert error < 2e-8
        # Body has only the five even frequencies from -4 through 4.
        select = (abs(fourier) <= 4) & (fourier % 2 == 0)
        assert np.max(abs(coeff[~select, 0])) < 1e-9
        roots = np.roots(coeff[select, 0][::-1])
        root_phases = sorted(
            (np.angle(z) / 2 + turn * np.pi) % (2 * np.pi)
            for z in roots
            if abs(abs(z) - 1) < 1e-7
            for turn in (0, 1)
        )
        assert len(root_phases) == 4 and np.min(np.diff(root_phases)) > 1e-5
        boundaries = [0, *root_phases, 2 * np.pi]

        def density(t):
            value = np.real(np.exp(1j * fourier[select] * t) @ coeff[select, 0])
            return np.exp(strength * (np.cos(t - phase) - 1)) * value / (2 * np.pi)

        signed_parts = [
            quad(density, a, b, epsabs=1e-13, epsrel=1e-12)[0]
            for a, b in zip(boundaries, boundaries[1:])
        ]
        integrals = np.einsum("i,ij->j", factors, coeff)
        assert np.max(abs(integrals.imag)) < 1e-10
        assert abs(sum(signed_parts) - integrals[0].real) < 1e-11
        estimates.append(
            (integrals.real, sum(map(abs, signed_parts)), error, len(root_phases))
        )
    base_abs = estimates[1][1]
    return dict(
        job=fixture[0]["job"],
        site=int(site),
        direction=int(mu),
        beta=8,
        staple_strength=strength,
        staple_phase=phase,
        results=[
            dict(
                mass=str(m),
                unit_circle_roots=roots,
                held_out_error=error,
                negative_conditional_probability=(1 - v[0] / norm) / 2,
                signed_weight_under_absolute_base=v[0] / base_abs,
                channels_under_absolute_base=(v[1:] / base_abs)
                .reshape(3, 3, 2)
                .tolist(),
            )
            for m, (v, norm, error, roots) in zip(masses, estimates)
        ],
    )


if __name__ == "__main__":
    print(
        json.dumps(
            evaluate(
                Path(sys.argv[1])
                if len(sys.argv) > 1
                else Path(__file__).resolve().parents[1]
            ),
            indent=2,
            allow_nan=False,
        )
    )
