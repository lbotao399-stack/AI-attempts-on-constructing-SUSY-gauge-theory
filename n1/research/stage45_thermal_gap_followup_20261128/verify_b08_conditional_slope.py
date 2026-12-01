"""Finite thermal Wilson fixture for a connected local mass mark."""

from pathlib import Path
from runpy import run_path

import numpy as np
from scipy.spatial.transform import Rotation


def check():
    old = run_path(str(Path(__file__).with_name("verify_b08_compact_root.py")))
    fixture, sites = old["fixture"], old["sites"]
    fine, coarse = sites(old["FINE_PERIODS"]), sites(old["COARSE_PERIODS"])
    fine_edges = [(x, mu) for x in fine for mu in range(4)]
    B = {(x, mu): np.eye(3) for x in coarse for mu in range(4)}
    rng = np.random.default_rng(9144)
    directions = rng.normal(size=(4, len(fine_edges), 3))
    mass = -1 / 7000
    local_site = (2, 1, 0, 4)

    def coefficients(angle, local_mass=0.0):
        records = []
        for data in directions:
            U = dict(zip(fine_edges, Rotation.from_rotvec(angle * data).as_matrix()))
            result = fixture(U, B, False, mass, local_site, local_mass)
            records.append(result)
        values = np.array(records)
        log_weights = values[:, 4]
        weights = np.exp(log_weights - max(log_weights))
        weights /= weights.sum()
        mean = weights @ values
        covariance = weights @ (values[:, 0] * values[:, 3]) - mean[0] * mean[3]
        return mean[0], mean[2] + covariance, covariance

    gains = []
    for angle in (0.04, 0.02, 0.01):
        value, slope, covariance = coefficients(angle)
        gains.append(covariance)
        if angle == 0.04:
            diff = (coefficients(angle, 1e-4)[0] - coefficients(angle, -1e-4)[0]) / 2e-4
            assert abs(diff - slope) < 2e-10
            print(f"Normalized local-mark derivative: analytic {slope:.12g}, finite difference {diff:.12g}")
        print(f"Angle {angle:.3g}: normalized scalar {value:.9g}, connected mark {covariance:+.10g}")

    ratios = np.array(gains[:-1]) / np.array(gains[1:])
    assert np.all(abs(ratios - 16) < 1.8)
    print("Halving the common fine-link angle divided the covariance by", ratios)


if __name__ == "__main__":
    check()
