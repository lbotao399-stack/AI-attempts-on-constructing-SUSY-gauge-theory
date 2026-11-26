"""Recover the conditional rotation-response coefficient from the archived physical phase scan."""

import json
from pathlib import Path
import zlib
import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq


def replay(path):
    records = []
    for line in path.read_bytes().splitlines():
        data, crc = line.rsplit(b" ", 1)
        assert zlib.crc32(data) == int(crc)
        records.append(json.loads(data))
    phases = [r for r in records if r["kind"] == "phase"]
    n = 16
    assert len(phases) == n + 2 and all(
        r["m"] == -3 / 4 and r["link"] == 4257 for r in phases
    )
    period = 2 * np.pi
    assert np.allclose(
        [r["theta"] for r in phases[:n]], period * np.arange(n) / n, rtol=0, atol=2e-15
    )
    anchor = max(r["log_abs_pf"] for r in phases)
    measured = np.array([r["sign"] * np.exp(r["log_abs_pf"] - anchor) for r in phases])
    # Subtract the first energy to remove the additive field-independent action.
    price = (
        -8
        * 6
        * 6**4
        * np.array(
            [r["plaquette_price"] - phases[0]["plaquette_price"] for r in phases]
        )
    )
    freqs = np.array([-4, -2, 0, 2, 4])
    pf = np.fft.fft(measured[:n])[freqs % n] / n
    energy_freqs = np.array([-1, 0, 1])
    energy = np.fft.fft(price[:n])[energy_freqs % n] / n

    def value(theta):
        return float(np.real(pf @ np.exp(1j * freqs * theta)))

    def slope(theta):
        return float(np.real((1j * freqs * pf) @ np.exp(1j * freqs * theta)))

    def log_weight(theta):
        return float(np.real(energy @ np.exp(1j * energy_freqs * theta)))

    def density(theta):
        return np.exp(log_weight(theta)) * abs(value(theta))

    residual = [
        max(abs(value(r["theta"]) - y) for r, y in zip(phases, measured)),
        max(abs(log_weight(r["theta"]) - v) for r, v in zip(phases, price)),
    ]
    assert residual[0] < 2e-11 and residual[1] < 2e-10
    roots = []
    for r in records:
        if r["kind"] == "candidate_root":
            u = r["theta"] % period
            roots.append(brentq(value, u - 0.001, u + 0.001, xtol=1e-14))
    roots.sort()
    quartic = np.roots(pf[::-1])
    assert len(roots) == 4 and len(set(np.round(roots, 8))) == 4
    assert sum(abs(abs(z) - 1) < 1e-6 for z in quartic) * 2 == len(roots)
    boundaries = [0, *roots, period]
    norm = sum(
        quad(density, a, b, epsabs=1e-12, epsrel=1e-12)[0]
        for a, b in zip(boundaries, boundaries[1:])
    )
    coefficient = sum(np.exp(log_weight(u)) * abs(slope(u)) for u in roots) / norm
    # These finite rotations are in the original generator -i sigma/2.
    checks = []
    for epsilon in (1 / 64, 1 / 256, 1 / 1024):
        delta = epsilon / 2
        crossing = accepted = 0.0
        for u in roots:
            crossing += quad(density, u - delta, u, epsabs=1e-15)[0]
            accepted += quad(
                lambda t: min(density(t), density(t + delta)),
                u - delta,
                u,
                epsabs=1e-15,
            )[0]
        checks.append(
            dict(
                rotation=epsilon,
                flip_over_rotation_squared=crossing / (norm * epsilon**2),
                accepted_flip_over_rotation_squared=accepted / (norm * epsilon**2),
            )
        )
    assert (
        abs(checks[-1]["flip_over_rotation_squared"] - coefficient / 8)
        < 0.002 * coefficient / 8
    )
    assert (
        abs(checks[-1]["accepted_flip_over_rotation_squared"] - coefficient / 16)
        < 0.002 * coefficient / 16
    )
    return dict(
        job=phases[0]["job"],
        link=4257,
        beta=8,
        mass="-3/4",
        roots=roots,
        scaled_pf_and_log_weight_residual=residual,
        angular_normalization=norm,
        force_tail_coefficient=coefficient / 4,
        hellinger_coefficient=coefficient / 8,
        deterministic_flip_coefficient=coefficient / 8,
        accepted_flip_coefficient=coefficient / 16,
        finite_rotations=checks,
    )


if __name__ == "__main__":
    print(json.dumps(replay(Path(__file__).with_name("circle.rows")), indent=2))
